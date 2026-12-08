/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Macroscopic.CorrectedFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.IntegrationByParts
import StationaryKFP.Torus.Lattice

/-!
# The weighted Dirichlet identity, and uniqueness given a positive solution

Part of **the Kato–Hopf route** (ruling R6), the proof that the normalized solutions `u_ε` are
positive and unique without the Krein–Rutman theorem or the strong maximum principle (l.232–237). It
formalizes, for smooth periodic functions, the weighted Dirichlet identity
`eq:Leps-dirichlet-identity` of `lem:resolvent` in `main-ndim-projection.tex` (commit `1f1676f`,
l.2030–2046). From it, it proves the uniqueness statement of `lem:resolvent` (l.1998–1999; Step 3,
l.2080–2088) for smooth solutions of `eq:stationary-approx`, given one positive normalized solution.

Write `𝓛 w = ∇·(F w) − ε Δw` (`stationaryCorrectedOperator`), where `F = b − ε (D_x b) b`, and
`J = F u − ε ∇u` (`correctedFlux b ε u`). For smooth periodic `u` and `θ`:
* `F u θ − ε ∇(u θ) = θ J − ε u ∇θ` (`correctedFlux_mul`, l.2033–2036);
* `𝓛(u θ)` is the divergence of this field (`divergence_correctedFlux`), so integration by parts
  on `𝕋ⁿ` gives `∫ θ 𝓛(u θ) = −∫ J·∇(θ²/2) + ε ∫ u |∇θ|²` for every real `ε`
  (`integral_mul_stationaryCorrectedOperator_mul_eq_add`, l.2040–2046);
* if `𝓛 u = 0`, then `∇·J = 0`, a second integration by parts removes the `J` term, and
  `∫ θ 𝓛(u θ) = ε ∫ u |∇θ|²` (`integral_mul_stationaryCorrectedOperator_mul`).

The source states the identity for `θ ∈ H¹(𝕋ⁿ)` and the normalized solution `u_ε`. This module
proves it for smooth periodic `θ` and every smooth periodic `u` (a solution, for the last item).
As the graph's note on `eq:Leps-dirichlet-identity` says, the identity needs no positivity of `u`.

**Uniqueness given a positive solution** (`eq_of_isCorrectedStationaryDensity_of_pos`). If `u₁`
and `u₂` are normalized smooth solutions and `u₁ > 0`, then `θ = u₂/u₁` is smooth and periodic
with `u₁ θ = u₂`, so the identity gives `ε ∫ u₁ |∇θ|² = ∫ θ 𝓛 u₂ = 0`. The integrand is
continuous, nonnegative and periodic, so it vanishes everywhere. With `u₁ > 0`, `∇θ ≡ 0`, so `θ`
is a constant `κ`, and the masses `1 = ∫ u₂ = κ ∫ u₁ = κ` give `κ = 1`. This is the argument of
Steps 1 and 3 of `lem:resolvent` with zero right-hand side and the weight `u₁` in place of `u_ε`.
The source's Step 3 goes through the resolvent bound `eq:limit-H1-resolvent` for `0 < ε ≤ 1`, and
through bounds above and below on `u_ε` for `ε > 1`. Here the identity is applied directly, so
the proof needs no bound on the weight, no Poincaré inequality and no resolvent bound.

The last theorem is a conditional helper under its own name: its hypothesis `u₁ > 0` is explicit,
and `Macroscopic/Positivity` discharges it by proving that every normalized solution is positive
(Kato's bound, the nodal lemma and the Hopf lemma). Nothing in this module assumes the
Krein–Rutman theorem, a maximum principle, elliptic regularity, or an existence, positivity or
uniqueness statement for `eq:stationary-approx`.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Calculus helpers -/

/-- A continuous function is integrable on `𝕋ⁿ`: the unit cube lies in the compact `[0,1]ⁿ`. -/
private theorem integrable_torus_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume := by
  have hK : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine (hg.continuousOn.integrableOn_compact hK).mono_set fun x hx => ?_
  exact ⟨WithLp.ofLp x, mem_univ_pi.2 fun i => Ioo_subset_Icc_self (hx i), WithLp.toLp_ofLp _ _⟩

/-- A differentiable function whose gradient vanishes everywhere is constant. -/
private theorem eq_of_gradient_eq_zero {w : Vec n → ℝ} (hw : Differentiable ℝ w)
    (h : ∀ x, ∇ w x = 0) (x y : Vec n) : w x = w y := by
  refine is_const_of_fderiv_eq_zero hw (fun z => ?_) x y
  ext v
  rw [← inner_gradient_left, h z, inner_zero_left, zero_apply]

/-- The product rule for the gradient: `∇(u θ) = θ ∇u + u ∇θ`. -/
private theorem gradient_mul_eq {u θ : Vec n → ℝ} {x : Vec n} (hu : DifferentiableAt ℝ u x)
    (hθ : DifferentiableAt ℝ θ x) :
    ∇ (fun y => u y * θ y) x = θ x • ∇ u x + u x • ∇ θ x := by
  simp only [gradient, fderiv_fun_mul hu hθ, map_add, map_smul]
  rw [add_comm]

/-- The gradient of `θ²/2` is `θ ∇θ`. -/
private theorem gradient_sq_div_two {θ : Vec n → ℝ} {x : Vec n} (hθ : DifferentiableAt ℝ θ x) :
    ∇ (fun y => θ y ^ 2 / 2) x = θ x • ∇ θ x := by
  have hΦ : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (θ x) (θ x) := by
    convert (hasDerivAt_pow 2 (θ x)).div_const 2 using 1
    ring
  calc ∇ (fun y => θ y ^ 2 / 2) x = deriv (fun s : ℝ => s ^ 2 / 2) (θ x) • ∇ θ x :=
        gradient_comp hΦ.differentiableAt hθ
    _ = θ x • ∇ θ x := by rw [hΦ.deriv]

/-- The divergence of a `C¹` vector field is continuous. -/
private theorem continuous_divergence {G : Vec n → Vec n} (hG : ContDiff ℝ 1 G) :
    Continuous (divergence G) := by
  have hD := hG.continuous_fderiv one_ne_zero
  exact continuous_finsetSum _ fun i _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous.comp
      (hD.clm_apply continuous_const)

/-- The corrected drift `F = b − εc` of a periodic flow is periodic. -/
private theorem isPeriodic_correctedDrift {b : Vec n → Vec n} (hb_per : IsPeriodic b) (ε : ℝ) :
    IsPeriodic (correctedDrift b ε) := fun z x => by
  simp only [correctedDrift, hb_per z x, hb_per.isPeriodic_acceleration z x]

/-- The corrected flux of a periodic density in a periodic flow is periodic. -/
private theorem isPeriodic_correctedFlux {b : Vec n → Vec n} (hb_per : IsPeriodic b) (ε : ℝ)
    {w : Vec n → ℝ} (hw : IsPeriodic w) : IsPeriodic (correctedFlux b ε w) := fun z x => by
  simp only [correctedFlux, hw z x, isPeriodic_correctedDrift hb_per ε z x,
    isPeriodic_gradient hw z x]

/-- The corrected flux of a smooth density in a smooth flow is smooth. -/
private theorem contDiff_correctedFlux {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (correctedFlux b ε w) :=
  (hw.smul (contDiff_correctedDrift hb ε)).sub ((contDiff_gradient hw).const_smul ε)

/-! ### Integration by parts on the torus -/

/-- The divergence of a `C¹` periodic vector field has integral zero over `𝕋ⁿ`. -/
private theorem integral_divergence_eq_zero {G : Vec n → Vec n} (hG : ContDiff ℝ 1 G)
    (hper : IsPeriodic G) : ∫ x, divergence G x ∂torusVolume = 0 := by
  have hd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hci : ∀ i, ContDiff ℝ 1 fun y => G y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hG
  have hcp : ∀ i, IsPeriodic fun y => G y i := fun i z x => by simp only [hper z x]
  have hcoord : ∀ x i, fderiv ℝ G x (EuclideanSpace.single i 1) i =
      fderiv ℝ (fun y => G y i) x (EuclideanSpace.single i 1) := fun x i => by
    rw [(hasFDerivAt_coord (hd x).hasFDerivAt i).fderiv]
    rfl
  have hint : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => G y i) x (EuclideanSpace.single i 1)) torusVolume := fun i =>
    integrable_torus_of_continuous
      (((hci i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  simp only [divergence, hcoord]
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_eq_zero fun i _ => integral_fderiv_eq_zero_of_isPeriodic (hci i) (hcp i) _

/-- **Integration by parts on `𝕋ⁿ` against a vector field**: `∫ θ ∇·G = −∫ G·∇θ` for `C¹`
periodic `θ` and `G`. -/
private theorem integral_mul_divergence_eq_neg {θ : Vec n → ℝ} {G : Vec n → Vec n}
    (hθ : ContDiff ℝ 1 θ) (hθ_per : IsPeriodic θ) (hG : ContDiff ℝ 1 G)
    (hG_per : IsPeriodic G) :
    ∫ x, θ x * divergence G x ∂torusVolume = -∫ x, ⟪G x, ∇ θ x⟫ ∂torusVolume := by
  have hθd : Differentiable ℝ θ := hθ.differentiable one_ne_zero
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have h0 := integral_divergence_eq_zero (hθ.fun_smul hG)
    (fun z x => by simp only [hθ_per z x, hG_per z x])
  have hsplit : ∀ x, divergence (fun y => θ y • G y) x = ⟪G x, ∇ θ x⟫ + θ x * divergence G x :=
    fun x => divergence_smul (hθd x) (hGd x)
  have hi1 : Integrable (fun x => ⟪G x, ∇ θ x⟫) torusVolume :=
    integrable_torus_of_continuous (hG.continuous.inner (continuous_gradient hθ))
  have hi2 : Integrable (fun x => θ x * divergence G x) torusVolume :=
    integrable_torus_of_continuous (hθ.continuous.mul (continuous_divergence hG))
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hi1 hi2] at h0
  linarith

/-! ### The weighted Dirichlet identity -/

/-- **The flux of `u θ`** (the vector field identity of graph node `eq:Leps-dirichlet-identity`,
`main-ndim-projection.tex` l.2033–2036; uniqueness in the Kato–Hopf route). With `J = F u − ε ∇u`
the corrected flux of `u`, the corrected flux of `u θ` is `F u θ − ε ∇(u θ) = θ J − ε u ∇θ`, at
every point where `u` and `θ` are differentiable. The source states it for the normalized solution
`u_ε` and `θ ∈ H¹`; this is the smooth case, pointwise, for any `b`, `ε` and `u`. -/
theorem correctedFlux_mul {b : Vec n → Vec n} {ε : ℝ} {u θ : Vec n → ℝ} {x : Vec n}
    (hu : DifferentiableAt ℝ u x) (hθ : DifferentiableAt ℝ θ x) :
    correctedFlux b ε (fun y => u y * θ y) x =
      θ x • correctedFlux b ε u x - (ε * u x) • ∇ θ x := by
  simp only [correctedFlux, gradient_mul_eq hu hθ, smul_sub, smul_add, smul_smul]
  rw [mul_comm (u x) (θ x), mul_comm ε (θ x)]
  abel

/-- **The weighted Dirichlet identity, first equality** (graph node `eq:Leps-dirichlet-identity`,
`main-ndim-projection.tex` l.2040–2046, from the flux identity of l.2033–2038; uniqueness in the
Kato–Hopf route). For smooth `ℤⁿ`-periodic `b`, `u` and `θ` and every real `ε`,
`⟨𝓛(u θ), θ⟩ = ∫_{𝕋ⁿ} θ 𝓛(u θ) = −∫_{𝕋ⁿ} J·∇(θ²/2) + ε ∫_{𝕋ⁿ} u |∇θ|²`, where
`J = F u − ε ∇u`. The source states it for the normalized solution `u_ε` and `θ ∈ H¹`; this is the
smooth case, and it uses neither the equation nor positivity of `u`. -/
theorem integral_mul_stationaryCorrectedOperator_mul_eq_add {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {u θ : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u) (hθ : ContDiff ℝ ∞ θ)
    (hθ_per : IsPeriodic θ) :
    ∫ x, θ x * stationaryCorrectedOperator b ε (fun y => u y * θ y) x ∂torusVolume =
      -(∫ x, ⟪correctedFlux b ε u x, ∇ (fun y => θ y ^ 2 / 2) x⟫ ∂torusVolume)
        + ε * ∫ x, u x * ‖∇ θ x‖ ^ 2 ∂torusVolume := by
  have huθ : ContDiff ℝ ∞ fun y => u y * θ y := hu.mul hθ
  have huθ_per : IsPeriodic fun y => u y * θ y := fun z x => by
    simp only [hu_per z x, hθ_per z x]
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hθ1 : ContDiff ℝ 1 θ := contDiff_infty.1 hθ 1
  -- `𝓛(u θ)` is the divergence of the corrected flux of `u θ`.
  have h1 : ∀ x, θ x * stationaryCorrectedOperator b ε (fun y => u y * θ y) x =
      θ x * divergence (correctedFlux b ε fun y => u y * θ y) x := fun x => by
    rw [divergence_correctedFlux hb ε huθ x]
  -- The flux identity, tested against `∇θ`.
  have h2 : ∀ x, ⟪correctedFlux b ε (fun y => u y * θ y) x, ∇ θ x⟫ =
      ⟪correctedFlux b ε u x, ∇ (fun y => θ y ^ 2 / 2) x⟫ - ε * (u x * ‖∇ θ x‖ ^ 2) :=
    fun x => by
      rw [correctedFlux_mul (hud x) (hθd x), gradient_sq_div_two (hθd x), inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
  have hA : Integrable
      (fun x => ⟪correctedFlux b ε u x, ∇ (fun y => θ y ^ 2 / 2) x⟫) torusVolume :=
    integrable_torus_of_continuous ((contDiff_correctedFlux hb ε hu).continuous.inner
      (continuous_gradient ((hθ1.pow 2).div_const 2)))
  have hB : Integrable (fun x => ε * (u x * ‖∇ θ x‖ ^ 2)) torusVolume :=
    integrable_torus_of_continuous
      (continuous_const.mul (hu.continuous.mul ((continuous_gradient hθ1).norm.pow 2)))
  rw [integral_congr_ae (ae_of_all _ h1),
    integral_mul_divergence_eq_neg hθ1 hθ_per
      (contDiff_infty.1 (contDiff_correctedFlux hb ε huθ) 1)
      (isPeriodic_correctedFlux hb_per ε huθ_per),
    integral_congr_ae (ae_of_all _ h2), integral_sub hA hB, integral_const_mul]
  ring

/-- **The weighted Dirichlet identity** `eq:Leps-dirichlet-identity` (`main-ndim-projection.tex`
l.2040–2046; the `J` term vanishes by graph node `lem:resolvent#stationary-flux`, l.2030–2032;
uniqueness in the Kato–Hopf route). For a smooth periodic solution `u` of `eq:stationary-approx` and
smooth periodic `θ`, `⟨𝓛(u θ), θ⟩ = ∫_{𝕋ⁿ} θ 𝓛(u θ) = ε ∫_{𝕋ⁿ} u |∇θ|²`, for every real `ε`.
The source states it for the normalized solution `u_ε` and `θ ∈ H¹`; this is the smooth case, for
every periodic solution `u`, of any sign and mass. -/
theorem integral_mul_stationaryCorrectedOperator_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {u θ : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u)
    (heq : ∀ x, stationaryCorrectedOperator b ε u x = 0) (hθ : ContDiff ℝ ∞ θ)
    (hθ_per : IsPeriodic θ) :
    ∫ x, θ x * stationaryCorrectedOperator b ε (fun y => u y * θ y) x ∂torusVolume =
      ε * ∫ x, u x * ‖∇ θ x‖ ^ 2 ∂torusVolume := by
  have hsq : ContDiff ℝ 1 fun y => θ y ^ 2 / 2 := ((contDiff_infty.1 hθ 1).pow 2).div_const 2
  have hsq_per : IsPeriodic fun y => θ y ^ 2 / 2 := fun z x => by simp only [hθ_per z x]
  -- `∇·J = 𝓛 u = 0`, so the `J` term vanishes.
  have hJ : ∫ x, ⟪correctedFlux b ε u x, ∇ (fun y => θ y ^ 2 / 2) x⟫ ∂torusVolume = 0 := by
    have h := integral_mul_divergence_eq_neg hsq hsq_per
      (contDiff_infty.1 (contDiff_correctedFlux hb ε hu) 1)
      (isPeriodic_correctedFlux hb_per ε hu_per)
    simp only [divergence_correctedFlux hb ε hu, heq, mul_zero, integral_zero] at h
    linarith
  rw [integral_mul_stationaryCorrectedOperator_mul_eq_add hb hb_per ε hu hu_per hθ hθ_per, hJ,
    neg_zero, zero_add]

/-! ### Uniqueness given a positive solution -/

/-- **Uniqueness given one positive normalized solution** (the smooth case, given a positive
solution, of graph node `lem:resolvent#uniqueness`, `main-ndim-projection.tex` l.1998–1999, which
the source states for `H¹` solutions; by the argument of `lem:resolvent`, Steps 1 and 3,
l.2030–2046 and l.2080–2088, with zero right-hand side; uniqueness in the Kato–Hopf route). If `u₁`
and `u₂` are normalized smooth solutions of `eq:stationary-approx` for `ε > 0` and `u₁ > 0`
everywhere, then `u₂ = u₁`: with `θ = u₂/u₁`, `eq:Leps-dirichlet-identity` gives
`ε ∫_{𝕋ⁿ} u₁ |∇θ|² = ⟨𝓛 u₂, θ⟩ = 0`, so `θ` is constant, and the masses make it `1`. A conditional
helper: its hypothesis `u₁ > 0` is explicit, and `IsCorrectedStationaryDensity.unique` discharges it
with `IsCorrectedStationaryDensity.pos`. -/
theorem eq_of_isCorrectedStationaryDensity_of_pos {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : Vec n → ℝ}
    (h₁ : IsCorrectedStationaryDensity b ε u₁) (h₂ : IsCorrectedStationaryDensity b ε u₂)
    (hpos : ∀ x, 0 < u₁ x) : u₂ = u₁ := by
  obtain ⟨hs₁, hper₁, heq₁, hmass₁⟩ := h₁
  obtain ⟨hs₂, hper₂, heq₂, hmass₂⟩ := h₂
  have hne : ∀ x, u₁ x ≠ 0 := fun x => (hpos x).ne'
  -- The quotient `θ = u₂/u₁`: smooth, periodic, and `u₁ θ = u₂`.
  have hθs : ContDiff ℝ ∞ fun y => u₂ y / u₁ y := hs₂.fun_div hs₁ hne
  have hθ_per : IsPeriodic fun y => u₂ y / u₁ y := fun z x => by
    simp only [hper₁ z x, hper₂ z x]
  have hprod : (fun y => u₁ y * (u₂ y / u₁ y)) = u₂ :=
    funext fun y => mul_div_cancel₀ (u₂ y) (hne y)
  -- The weighted Dirichlet identity: `ε ∫ u₁ |∇θ|² = ∫ θ 𝓛 u₂ = 0`.
  have hI := integral_mul_stationaryCorrectedOperator_mul hb hb_per ε hs₁ hper₁ heq₁ hθs hθ_per
  rw [hprod] at hI
  simp only [heq₂, mul_zero, integral_zero] at hI
  have hint0 : ∫ x, u₁ x * ‖∇ (fun y => u₂ y / u₁ y) x‖ ^ 2 ∂torusVolume = 0 := by
    rcases mul_eq_zero.1 hI.symm with h | h
    · exact absurd h hε.ne'
    · exact h
  -- The integrand is continuous, nonnegative and periodic, so it vanishes everywhere.
  have hgc : Continuous fun x => u₁ x * ‖∇ (fun y => u₂ y / u₁ y) x‖ ^ 2 :=
    hs₁.continuous.mul ((continuous_gradient (contDiff_infty.1 hθs 1)).norm.pow 2)
  have hae : (fun x => u₁ x * ‖∇ (fun y => u₂ y / u₁ y) x‖ ^ 2) =ᵐ[torusVolume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hpos x).le (sq_nonneg _))
      (integrable_torus_of_continuous hgc)).1 hint0
  have hae' : ∀ᵐ x, u₁ x * ‖∇ (fun y => u₂ y / u₁ y) x‖ ^ 2 = 0 :=
    ae_of_ae_torusVolume (P := fun x => u₁ x * ‖∇ (fun y => u₂ y / u₁ y) x‖ ^ 2 = 0)
      (fun z x => by rw [hper₁ z x, isPeriodic_gradient hθ_per z x]) hae
  have hzero : (fun x => u₁ x * ‖∇ (fun y => u₂ y / u₁ y) x‖ ^ 2) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hgc continuous_const).1 hae'
  -- So `∇θ ≡ 0`, `θ` is a constant `κ`, `u₂ = κ u₁`, and the masses give `κ = 1`.
  have hgrad : ∀ x, ∇ (fun y => u₂ y / u₁ y) x = 0 := fun x => by
    have h := congrFun hzero x
    simpa [hne x] using h
  have hconst : ∀ x, u₂ x / u₁ x = u₂ 0 / u₁ 0 := fun x =>
    eq_of_gradient_eq_zero (hθs.differentiable (by simp)) hgrad x 0
  have hu₂ : ∀ x, u₂ x = u₂ 0 / u₁ 0 * u₁ x := fun x => by
    rw [← hconst x, div_mul_cancel₀ _ (hne x)]
  have hκ : u₂ 0 / u₁ 0 = 1 := by
    rw [integral_congr_ae (ae_of_all _ hu₂), integral_const_mul, hmass₁, mul_one] at hmass₂
    exact hmass₂
  funext x
  rw [hu₂ x, hκ, one_mul]

end StationaryKFP
