/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.GalerkinLimit
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.FourierBasic
import StationaryKFP.Torus.FourierCoefficients
import StationaryKFP.Torus.FourierSeries
import StationaryKFP.Torus.FourierUniqueness
import StationaryKFP.Torus.L2NormIntegral

/-!
# Existence of the normalized corrected stationary density

This module proves the existence of `u_ε`. For a smooth `ℤⁿ`-periodic `b`
and every `ε > 0`, it constructs a normalized smooth `ℤⁿ`-periodic solution of
`eq:stationary-approx` of `main-ndim-projection.tex` (commit `1f1676f`, l.228–231), with neither
`2 ≤ n` nor `∇·b = 0`. It formalizes the graph node `sec:intro.stationary-densities#approx-positive`
(l.233–236), whose smoothness clause `#approx-smooth` (l.236–237) is part of the solution class,
and the library form of the root `sec:intro.stationary-approx-existence-uniqueness` (l.219–241).

Write `F = b − ε (D_x b) b` (`correctedDrift`) and `𝓛v = ∇·(vF) − εΔv`
(`stationaryCorrectedOperator`).
- `exists_ne_zero_stationaryCorrectedOperator_eq_zero` (the existence step of `#approx-positive`,
  l.233–236; no graph node of its own): a nonzero smooth periodic real `v` with `𝓛v = 0`. The
  Fourier coefficients `cᵢ` of the coordinates of `F` decay rapidly
  (`isRapidDecay_torusFourierCoeff`); the Galerkin limit `exists_galerkin_solution` gives a nonzero
  `a` with weighted sup bounds, hence rapidly decaying (`isRapidDecay_of_forall_bound`); and
  `u = Σ_k a_k e_k` is smooth and periodic with `û = a` (`contDiff_torusFourierSeries`,
  `isPeriodic_torusFourierSeries`, `torusFourierCoeff_torusFourierSeries`). The complex operator
  `Σᵢ ∂ᵢ(u Fᵢ) − ε Σᵢ ∂ᵢ∂ᵢ u` of `u` (the private `complexOperator`) has, by the integration by
  parts `torusFourierCoeff_fderiv_single` and the product rule
  `torusFourierCoeff_torusFourierSeries_mul`, exactly the coefficients of the Galerkin equation, so
  they vanish and the operator is zero (`eq_zero_of_torusFourierCoeff_eq_zero`). Its real and
  imaginary parts are `𝓛(re ∘ u)` and `𝓛(im ∘ u)`, and one of `re ∘ u`, `im ∘ u` is nonzero since
  `û = a ≠ 0`.
- `exists_isCorrectedStationaryDensity_of_ne_zero` (the sign-and-mass step of `#approx-positive`,
  l.235–236; no graph node of its own): a nonzero smooth periodic solution, rescaled to be `1` at a
  point, is positive everywhere by `pos_of_stationaryCorrectedOperator_eq_zero`; its mass
  is then positive, and dividing by it normalizes.
- `exists_isCorrectedStationaryDensity` (the headline; no graph node of its own): the two previous
  results.
- `exists_isCorrectedStationaryDensity_and_pos` (graph node `#approx-positive`): the headline and
  `IsCorrectedStationaryDensity.pos`.
- `IsCorrectedStationaryDensity.existsUnique` (library form of the root
  `sec:intro.stationary-approx-existence-uniqueness`, with the binders and conclusion of the frozen
  `stationary_approx_existsUnique_v1`): the headline and
  `IsCorrectedStationaryDensity.unique`.

The solution is *constructed*, by the Lean-only route "Fredholm or Galerkin existence for the `u`
companion" of ruling R6, and its sign and normalization come from the Kato–Hopf route (Kato's
inequality, a nodal lemma and the Hopf lemma: `pos_of_stationaryCorrectedOperator_eq_zero`,
`IsCorrectedStationaryDensity.pos`). Uniqueness comes from `IsCorrectedStationaryDensity.unique`.
Smoothness and periodicity are part of the frozen solution class `IsCorrectedStationaryDensity`
(`Defs`); the constructed function is smooth because its Fourier coefficients decay rapidly
(`contDiff_torusFourierSeries`). Nothing here assumes the Krein–Rutman theorem, the strong maximum
principle or elliptic regularity, which the source cites at l.232–237.
-/

public section

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace StationaryKFP

variable {n : ℕ}

/-- The derivative of `ℓ ∘ g`, for a continuous real-linear `ℓ : ℂ → ℝ`. -/
private theorem fderiv_clm_comp_apply {g : Vec n → ℂ} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) (ℓ : ℂ →L[ℝ] ℝ) (w : Vec n) :
    fderiv ℝ (fun y => ℓ (g y)) x w = ℓ (fderiv ℝ g x w) := by
  have h : HasFDerivAt (fun y => ℓ (g y)) (ℓ.comp (fderiv ℝ g x)) x :=
    ℓ.hasFDerivAt.comp x hg.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The operator of `eq:stationary-approx` commutes with constant multiples. -/
private theorem stationaryCorrectedOperator_const_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} {v : Vec n → ℝ} (hv : ContDiff ℝ ∞ v) (c : ℝ) (x : Vec n) :
    stationaryCorrectedOperator b ε (fun y => c * v y) x =
      c * stationaryCorrectedOperator b ε v x := by
  have hF := contDiff_correctedDrift hb ε
  have hvF : DifferentiableAt ℝ (fun y => v y • correctedDrift b ε y) x :=
    ((hv.smul hF).differentiable (by simp)) x
  have h1 : (fun y => (c * v y) • correctedDrift b ε y) =
      c • fun y => v y • correctedDrift b ε y := by
    funext y
    simp only [Pi.smul_apply, mul_smul]
  have h2 : divergence (fun y => (c * v y) • correctedDrift b ε y) x =
      c * divergence (fun y => v y • correctedDrift b ε y) x := by
    rw [h1]
    show ∑ i, fderiv ℝ (c • fun y => v y • correctedDrift b ε y) x
        (EuclideanSpace.single i 1) i =
      c * ∑ i, fderiv ℝ (fun y => v y • correctedDrift b ε y) x (EuclideanSpace.single i 1) i
    rw [fderiv_const_smul hvF c, Finset.mul_sum]
    rfl
  have h3 : Δ (fun y => c * v y) x = c * Δ v x := by
    have h := InnerProductSpace.laplacian_smul c (hv.contDiffAt.of_le (by simp)) (x := x)
    rw [smul_eq_mul] at h
    exact h
  show divergence (fun y => (c * v y) • correctedDrift b ε y) x - ε * Δ (fun y => c * v y) x =
    c * (divergence (fun y => v y • correctedDrift b ε y) x - ε * Δ v x)
  rw [h2, h3]
  ring

/-- The complex form `𝓛u = Σᵢ ∂ᵢ(u Fᵢ) − ε Σᵢ ∂ᵢ∂ᵢ u` of the operator of `eq:stationary-approx`. -/
private noncomputable def complexOperator (b : Vec n → Vec n) (ε : ℝ) (u : Vec n → ℂ)
    (x : Vec n) : ℂ :=
  ∑ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x (EuclideanSpace.single i 1) -
    (ε : ℂ) * ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)

/-- A real-linear `ℓ : ℂ → ℝ` with `ℓ(z r) = ℓ(z) r` (the real and imaginary parts) carries the
complex operator to the real one. -/
private theorem clm_complexOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) {ε : ℝ}
    {u : Vec n → ℂ} (hu : ContDiff ℝ ∞ u) (ℓ : ℂ →L[ℝ] ℝ)
    (hℓ : ∀ (z : ℂ) (r : ℝ), ℓ (z * r) = ℓ z * r) (x : Vec n) :
    ℓ (complexOperator b ε u x) = stationaryCorrectedOperator b ε (fun y => ℓ (u y)) x := by
  have hF := contDiff_correctedDrift hb ε
  have hv : ContDiff ℝ ∞ fun y => ℓ (u y) := ℓ.contDiff.comp hu
  have hdiv : divergence (fun y => ℓ (u y) • correctedDrift b ε y) x =
      ∑ i, ℓ (fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x
        (EuclideanSpace.single i 1)) := by
    show ∑ i, fderiv ℝ (fun y => ℓ (u y) • correctedDrift b ε y) x
        (EuclideanSpace.single i 1) i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    have hG : DifferentiableAt ℝ (fun y => ℓ (u y) • correctedDrift b ε y) x :=
      ((hv.smul hF).differentiable (by simp)) x
    have h1 := congrArg (fun L : Vec n →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (hasFDerivAt_coord hG.hasFDerivAt i).fderiv
    have h2 : (fun y => (ℓ (u y) • correctedDrift b ε y) i) =
        fun y => ℓ (u y * ((correctedDrift b ε y) i : ℂ)) := by
      funext y
      rw [hℓ, PiLp.smul_apply, smul_eq_mul]
    have hFi : ContDiff ℝ ∞ fun y => ((correctedDrift b ε y) i : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF)
    have hd : DifferentiableAt ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x :=
      ((hu.mul hFi).differentiable (by simp)) x
    simp only [h2] at h1
    rw [fderiv_clm_comp_apply hd] at h1
    exact h1.symm
  have hlap : Δ (fun y => ℓ (u y)) x =
      ℓ (∑ i, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) := by
    rw [laplacian_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hDv : DifferentiableAt ℝ (fderiv ℝ fun y => ℓ (u y)) x :=
      ((hv.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
    have h1 := congrArg (fun L : Vec n →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (hasFDerivAt_fderiv_apply hDv (EuclideanSpace.single j 1)).fderiv
    have h2 : (fun y => fderiv ℝ (fun y' => ℓ (u y')) y (EuclideanSpace.single j 1)) =
        fun y => ℓ (fderiv ℝ u y (EuclideanSpace.single j 1)) :=
      funext fun y => fderiv_clm_comp_apply ((hu.differentiable (by simp)) y) ℓ _
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
      (((hu.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)) x
    simp only [h2] at h1
    rw [fderiv_clm_comp_apply hd] at h1
    rw [h1]
    rfl
  show ℓ (∑ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x
      (EuclideanSpace.single i 1) - (ε : ℂ) * ∑ i, fderiv ℝ
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) =
    divergence (fun y => ℓ (u y) • correctedDrift b ε y) x - ε * Δ (fun y => ℓ (u y)) x
  rw [hdiv, hlap, map_sub, map_sum, ← Complex.real_smul, ℓ.map_smul, smul_eq_mul]

/-- The partial derivatives of a periodic function are periodic. -/
private theorem isPeriodic_fderiv_apply {g : Vec n → ℂ} (hg : IsPeriodic g) (v : Vec n) :
    IsPeriodic fun x => fderiv ℝ g x v := fun z x => by
  show fderiv ℝ g (x + latticeVec z) v = fderiv ℝ g x v
  rw [hg.isPeriodic_fderiv z x]

/-- The corrected drift of a periodic flow is periodic. -/
private theorem isPeriodic_correctedDrift' {b : Vec n → Vec n} (hb_per : IsPeriodic b) (ε : ℝ) :
    IsPeriodic (correctedDrift b ε) := fun z x => by
  show b (x + latticeVec z) - ε • acceleration b (x + latticeVec z) = b x - ε • acceleration b x
  rw [hb_per z x, hb_per.isPeriodic_acceleration z x]

/-- The coordinates of the corrected drift, as complex functions, are smooth. -/
private theorem contDiff_correctedDrift_coord {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    (i : Fin n) : ContDiff ℝ ∞ fun y => ((correctedDrift b ε y) i : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_correctedDrift hb ε))

/-- The coordinates of the corrected drift, as complex functions, are periodic. -/
private theorem isPeriodic_correctedDrift_coord {b : Vec n → Vec n} (hb_per : IsPeriodic b)
    (ε : ℝ) (i : Fin n) : IsPeriodic fun y => ((correctedDrift b ε y) i : ℂ) := fun z x => by
  show (((correctedDrift b ε (x + latticeVec z)) i : ℝ) : ℂ) = ((correctedDrift b ε x) i : ℂ)
  rw [isPeriodic_correctedDrift' hb_per ε z x]

/-- The complex operator of a smooth function is continuous. -/
private theorem continuous_complexOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    {u : Vec n → ℂ} (hu : ContDiff ℝ ∞ u) : Continuous (complexOperator b ε u) := by
  have hdu : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ u y (EuclideanSpace.single i 1) := fun i =>
    (contDiff_infty_iff_fderiv.1 hu).2.clm_apply contDiff_const
  show Continuous fun x => ∑ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x
      (EuclideanSpace.single i 1) - (ε : ℂ) * ∑ i, fderiv ℝ
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
  refine (continuous_finsetSum _ fun i _ => ?_).sub
    (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
  · exact ((hu.mul (contDiff_correctedDrift_coord hb ε i)).continuous_fderiv (by simp)).clm_apply
      continuous_const
  · exact ((hdu i).continuous_fderiv (by simp)).clm_apply continuous_const

/-- The complex operator of a periodic function is periodic. -/
private theorem isPeriodic_complexOperator {b : Vec n → Vec n} (hb_per : IsPeriodic b) (ε : ℝ)
    {u : Vec n → ℂ} (hu_per : IsPeriodic u) : IsPeriodic (complexOperator b ε u) := by
  intro z x
  have h1 : ∀ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) (x + latticeVec z)
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x (EuclideanSpace.single i 1) :=
    fun i => isPeriodic_fderiv_apply (fun z' y => by
      show u (y + latticeVec z') * _ = u y * _
      rw [hu_per z' y, isPeriodic_correctedDrift' hb_per ε z' y]) _ z x
  have h2 : ∀ i, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) (x + latticeVec z)
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) :=
    fun i => isPeriodic_fderiv_apply (isPeriodic_fderiv_apply hu_per _) _ z x
  show ∑ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) (x + latticeVec z)
      (EuclideanSpace.single i 1) - (ε : ℂ) * ∑ i, fderiv ℝ
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) (x + latticeVec z)
        (EuclideanSpace.single i 1) =
    ∑ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x
      (EuclideanSpace.single i 1) - (ε : ℂ) * ∑ i, fderiv ℝ
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
  simp only [h1, h2]

/-- The Fourier coefficients of the complex operator, by `torusFourierCoeff_fderiv_single`. -/
private theorem torusFourierCoeff_complexOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (ε : ℝ) {u : Vec n → ℂ} (hu : ContDiff ℝ ∞ u)
    (hu_per : IsPeriodic u) (k : Fin n → ℤ) :
    torusFourierCoeff (complexOperator b ε u) k =
      ∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) *
          torusFourierCoeff (fun x => u x * ((correctedDrift b ε x) i : ℂ)) k -
        (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * torusFourierCoeff u k := by
  have hdu : ∀ i, ContDiff ℝ ∞ fun y => fderiv ℝ u y (EuclideanSpace.single i 1) := fun i =>
    (contDiff_infty_iff_fderiv.1 hu).2.clm_apply contDiff_const
  have hmul : ∀ i, ContDiff ℝ ∞ fun y => u y * ((correctedDrift b ε y) i : ℂ) := fun i =>
    hu.mul (contDiff_correctedDrift_coord hb ε i)
  have hmul_per : ∀ i, IsPeriodic fun y => u y * ((correctedDrift b ε y) i : ℂ) :=
    fun i z y => by
      show u (y + latticeVec z) * _ = u y * _
      rw [hu_per z y, isPeriodic_correctedDrift' hb_per ε z y]
  have he : Continuous (torusFourier (-k)) := (contDiff_torusFourier (-k)).continuous
  have hA : ∀ i, Integrable (fun x => torusFourier (-k) x * fderiv ℝ
      (fun y => u y * ((correctedDrift b ε y) i : ℂ)) x (EuclideanSpace.single i 1))
      torusVolume := fun i => integrable_torusVolume_of_continuous
    (he.mul (((hmul i).continuous_fderiv (by simp)).clm_apply continuous_const))
  have hB : ∀ i, Integrable (fun x => torusFourier (-k) x * fderiv ℝ
      (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1))
      torusVolume := fun i => integrable_torusVolume_of_continuous
    (he.mul (((hdu i).continuous_fderiv (by simp)).clm_apply continuous_const))
  -- linearity of the coefficient
  have hsplit : torusFourierCoeff (complexOperator b ε u) k =
      ∑ i, torusFourierCoeff (fun x => fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ))
        x (EuclideanSpace.single i 1)) k -
      (ε : ℂ) * ∑ i, torusFourierCoeff (fun x => fderiv ℝ
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) k := by
    show ∫ x, torusFourier (-k) x * complexOperator b ε u x ∂torusVolume =
      ∑ i, ∫ x, torusFourier (-k) x * fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ))
        x (EuclideanSpace.single i 1) ∂torusVolume -
      (ε : ℂ) * ∑ i, ∫ x, torusFourier (-k) x * fderiv ℝ
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
          ∂torusVolume
    have e : (fun x => torusFourier (-k) x * complexOperator b ε u x) = fun x =>
        ∑ i, torusFourier (-k) x * fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ))
          x (EuclideanSpace.single i 1) -
        (ε : ℂ) * ∑ i, torusFourier (-k) x * fderiv ℝ
          (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
      funext x
      show torusFourier (-k) x * (∑ i, fderiv ℝ (fun y => u y * ((correctedDrift b ε y) i : ℂ))
          x (EuclideanSpace.single i 1) - (ε : ℂ) * ∑ i, fderiv ℝ
            (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) = _
      simp only [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, integral_sub (integrable_finsetSum _ fun i _ => hA i)
      ((integrable_finsetSum _ fun i _ => hB i).const_mul _),
      integral_finsetSum _ fun i _ => hA i, integral_const_mul,
      integral_finsetSum _ fun i _ => hB i]
  rw [hsplit]
  congr 1
  · exact Finset.sum_congr rfl fun i _ =>
      torusFourierCoeff_fderiv_single ((hmul i).of_le (by simp)) (hmul_per i) i k
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [torusFourierCoeff_fderiv_single ((hdu i).of_le (by simp))
      (isPeriodic_fderiv_apply hu_per _) i k,
      torusFourierCoeff_fderiv_single (hu.of_le (by simp)) hu_per i k]
    ring

/-- **A nonzero smooth periodic solution of `eq:stationary-approx`** (the existence step of
`sec:intro.stationary-densities#approx-positive`, l.233–236, by ruling R6's Galerkin route; no graph
node of its own): for smooth `ℤⁿ`-periodic `b` and `ε > 0` there is a nonzero smooth `ℤⁿ`-periodic
real `v` with `∇·(vF) − εΔv = 0`. Route: `cᵢ = ((Fᵢ : ℂ))^` decays rapidly; the Galerkin limit
`exists_galerkin_solution` gives `a`, rapidly decaying by its bounds, and `u = Σ_k a_k e_k` is
smooth and periodic with `û = a`. The complex `𝓛u = Σᵢ ∂ᵢ(u Fᵢ) − ε Σᵢ ∂ᵢ∂ᵢ u` has the coefficients
of the Galerkin equation (by integration by parts and the product rule), so all vanish and `𝓛u = 0`
(`eq_zero_of_torusFourierCoeff_eq_zero`). Then `re ∘ u` and `im ∘ u` solve the real equation
(`laplacian_eq_sum`, `hasFDerivAt_coord`), and one of them is nonzero since `û = a ≠ 0`. Nothing
assumes the Krein–Rutman theorem, a maximum principle or elliptic regularity. -/
theorem exists_ne_zero_stationaryCorrectedOperator_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Vec n → ℝ, ContDiff ℝ ∞ v ∧ IsPeriodic v ∧
      (∀ x, stationaryCorrectedOperator b ε v x = 0) ∧ v ≠ 0 := by
  have hc : ∀ i, IsRapidDecay (torusFourierCoeff fun y => ((correctedDrift b ε y) i : ℂ)) :=
    fun i => isRapidDecay_torusFourierCoeff (contDiff_correctedDrift_coord hb ε i)
      (isPeriodic_correctedDrift_coord hb_per ε i)
  obtain ⟨a, ha0, hab, -, heq⟩ := exists_galerkin_solution hε hc
  have ha : IsRapidDecay a := isRapidDecay_of_forall_bound hab
  have ha1 : Summable fun k => ‖a k‖ := by simpa using ha 0
  have hu : ContDiff ℝ ∞ (torusFourierSeries a) := contDiff_torusFourierSeries ha
  have hu_per : IsPeriodic (torusFourierSeries a) := isPeriodic_torusFourierSeries a
  have hcoeff : torusFourierCoeff (torusFourierSeries a) = a :=
    torusFourierCoeff_torusFourierSeries ha1
  -- the complex operator of `u = Σ a_k e_k` has the Galerkin equation's coefficients, hence is zero
  have hprod : ∀ (i : Fin n) (k : Fin n → ℤ),
      torusFourierCoeff (fun x => torusFourierSeries a x * ((correctedDrift b ε x) i : ℂ)) k =
        ∑' m, a m * torusFourierCoeff (fun y => ((correctedDrift b ε y) i : ℂ)) (k - m) :=
    fun i k => torusFourierCoeff_torusFourierSeries_mul ha1
      (integrable_torusVolume_of_continuous (contDiff_correctedDrift_coord hb ε i).continuous) k
  have hL : complexOperator b ε (torusFourierSeries a) = 0 := by
    refine eq_zero_of_torusFourierCoeff_eq_zero (continuous_complexOperator hb ε hu)
      (isPeriodic_complexOperator hb_per ε hu_per) fun k => ?_
    rw [torusFourierCoeff_complexOperator hb hb_per ε hu hu_per k, hcoeff]
    simp only [hprod]
    exact heq k
  -- its real and imaginary parts solve the real equation
  have hsol : ∀ (ℓ : ℂ →L[ℝ] ℝ), (∀ (z : ℂ) (r : ℝ), ℓ (z * r) = ℓ z * r) →
      ∀ x, stationaryCorrectedOperator b ε (fun y => ℓ (torusFourierSeries a y)) x = 0 :=
    fun ℓ hℓ x => by
      rw [← clm_complexOperator hb hu ℓ hℓ x, congrFun hL x, Pi.zero_apply, map_zero]
  have hre : ∀ (z : ℂ) (r : ℝ), Complex.reCLM (z * r) = Complex.reCLM z * r := fun z r => by
    simp only [Complex.reCLM_apply, Complex.re_mul_ofReal]
  have him : ∀ (z : ℂ) (r : ℝ), Complex.imCLM (z * r) = Complex.imCLM z * r := fun z r => by
    simp only [Complex.imCLM_apply, Complex.im_mul_ofReal]
  have hper : ∀ (ℓ : ℂ →L[ℝ] ℝ), IsPeriodic fun y => ℓ (torusFourierSeries a y) :=
    fun ℓ z x => by
      show ℓ (torusFourierSeries a (x + latticeVec z)) = ℓ (torusFourierSeries a x)
      rw [hu_per z x]
  by_cases hv : (fun y => Complex.reCLM (torusFourierSeries a y)) = 0
  · refine ⟨fun y => Complex.imCLM (torusFourierSeries a y), Complex.imCLM.contDiff.comp hu,
      hper _, hsol _ him, fun hw => ha0 ?_⟩
    -- otherwise `u = 0`, so `a = û = 0`
    have hu0 : torusFourierSeries a = 0 := funext fun y => Complex.ext
      (by simpa using congrFun hv y) (by simpa using congrFun hw y)
    rw [← hcoeff, hu0]
    funext k
    show ∫ x, torusFourier (-k) x * (0 : Vec n → ℂ) x ∂torusVolume = 0
    simp
  · exact ⟨_, Complex.reCLM.contDiff.comp hu, hper _, hsol _ hre, hv⟩

/-- **A nonzero solution normalizes** (the sign-and-mass step of
`sec:intro.stationary-densities#approx-positive`, l.235–236, by the Kato–Hopf route instead of the
strong maximum principle; no graph node of its own): for smooth `ℤⁿ`-periodic `b`, `ε > 0` and a
nonzero smooth `ℤⁿ`-periodic solution `v`, some multiple of `v` is a normalized smooth stationary
density. Route: `v p ≠ 0` for some `p`; `w = v / v p` solves the equation and `w p = 1 > 0`, so
`w > 0` everywhere (`pos_of_stationaryCorrectedOperator_eq_zero`); then `∫_{𝕋ⁿ} w > 0` and `w / ∫ w`
has mass one. -/
theorem exists_isCorrectedStationaryDensity_of_ne_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {v : Vec n → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv_per : IsPeriodic v)
    (hv_eq : ∀ x, stationaryCorrectedOperator b ε v x = 0) (hv0 : v ≠ 0) :
    ∃ u, IsCorrectedStationaryDensity b ε u := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hv0
  have hp' : v p ≠ 0 := hp
  -- `w = v / v p` solves the equation and is positive at `p`, hence everywhere
  have hw : ContDiff ℝ ∞ fun y => (v p)⁻¹ * v y := contDiff_const.mul hv
  have hw_per : IsPeriodic fun y => (v p)⁻¹ * v y := fun z x => by
    show (v p)⁻¹ * v (x + latticeVec z) = (v p)⁻¹ * v x
    rw [hv_per z x]
  have hw_eq : ∀ x, stationaryCorrectedOperator b ε (fun y => (v p)⁻¹ * v y) x = 0 := fun x => by
    rw [stationaryCorrectedOperator_const_mul hb hv, hv_eq x, mul_zero]
  have hwp : 0 < (fun y => (v p)⁻¹ * v y) p := by
    show 0 < (v p)⁻¹ * v p
    rw [inv_mul_cancel₀ hp']
    exact one_pos
  have hpos := pos_of_stationaryCorrectedOperator_eq_zero hb hb_per hε hw hw_per hw_eq hwp
  -- its mass is positive; divide by it
  have hint : Integrable (fun y => (v p)⁻¹ * v y) torusVolume :=
    integrable_torusVolume_of_continuous hw.continuous
  have hI : 0 < ∫ y, (v p)⁻¹ * v y ∂torusVolume := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hint]
    have hsupp : Function.support (fun y => (v p)⁻¹ * v y) = univ :=
      Set.eq_univ_of_forall fun x => (hpos x).ne'
    rw [hsupp, Measure.restrict_apply_univ, volume_unitCube]
    exact one_pos
  refine ⟨fun y => (∫ y, (v p)⁻¹ * v y ∂torusVolume)⁻¹ * ((v p)⁻¹ * v y),
    contDiff_const.mul hw, fun z x => ?_, fun x => ?_, ?_⟩
  · show _ * ((v p)⁻¹ * v (x + latticeVec z)) = _ * ((v p)⁻¹ * v x)
    rw [hv_per z x]
  · rw [stationaryCorrectedOperator_const_mul hb hw, hw_eq x, mul_zero]
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- **Existence of the normalized corrected stationary density** (no graph node of
its own: the existence half of `sec:intro.stationary-approx-existence-uniqueness` and of
`sec:intro.stationary-densities#approx-positive`, `main-ndim-projection.tex` l.232–237): for
smooth `ℤⁿ`-periodic `b` and every `ε > 0`, `eq:stationary-approx` has a normalized smooth
`ℤⁿ`-periodic solution. No `2 ≤ n` and no `∇·b = 0`. The two previous targets. -/
theorem exists_isCorrectedStationaryDensity {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) : ∃ u, IsCorrectedStationaryDensity b ε u := by
  obtain ⟨v, hv, hv_per, hv_eq, hv0⟩ :=
    exists_ne_zero_stationaryCorrectedOperator_eq_zero hb hb_per hε
  exact exists_isCorrectedStationaryDensity_of_ne_zero hb hb_per hε hv hv_per hv_eq hv0

/-- **A normalized positive solution exists** (graph node
`sec:intro.stationary-densities#approx-positive`, l.233–236; its smoothness, the node
`#approx-smooth`, l.236–237, is part of the solution class): for smooth `ℤⁿ`-periodic `b` and
`ε > 0` there is a normalized smooth solution of `eq:stationary-approx`, positive at every point.
The headline and `IsCorrectedStationaryDensity.pos`. -/
theorem exists_isCorrectedStationaryDensity_and_pos {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, IsCorrectedStationaryDensity b ε u ∧ ∀ x, 0 < u x := by
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact ⟨u, hu, hu.pos hb hb_per hε⟩

/-- **Existence and uniqueness of `u^ε_∞`** (library form of the root
`sec:intro.stationary-approx-existence-uniqueness`, l.219–241, with the binders and conclusion of
the frozen `stationary_approx_existsUnique_v1`): for every `ε > 0` there is exactly one normalized
smooth stationary density of the corrected approximation. The headline and
`IsCorrectedStationaryDensity.unique`; `2 ≤ n` and `∇·b = 0` are not used. The registered
provider is one application of this theorem. -/
theorem IsCorrectedStationaryDensity.existsUnique (_hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (_hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃! u, IsCorrectedStationaryDensity b ε u := by
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact ⟨u, hu, fun v hv => IsCorrectedStationaryDensity.unique hb hb_per hε hv hu⟩

end StationaryKFP
