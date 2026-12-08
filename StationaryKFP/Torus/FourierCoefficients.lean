/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
import StationaryKFP.Torus.IntegrationByParts
import StationaryKFP.Torus.L2NormIntegral
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.Lattice
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Fourier coefficients on the cell: integration by parts and rapid decay

The coefficient calculus for the construction of the normalized solution `u_ε` of
`eq:stationary-approx` (`main-ndim-projection.tex`, commit `1f1676f`, l.228–232). This module is
infrastructure, no graph node. In the notation of `StationaryKFP.Torus.FourierBasic` (the
characters `e_k`, the coefficients `f̂(k)` on the cell, and `|k| = ‖latticeVec k‖`), it proves:

* `torusFourierCoeff_fderiv_single`, integration by parts for Fourier coefficients:
  `(∂ᵢf)^(k) = 2πi kᵢ f̂(k)` for a `C¹` `ℤⁿ`-periodic `f : ℝⁿ → ℂ`;
* `summable_one_add_norm_latticeVec_rpow_neg`, the lattice sum `Σ_{k ∈ ℤⁿ} (1 + |k|)^{−p} < ∞`
  for `p > n`;
* `isRapidDecay_of_forall_bound`: weighted sup bounds `sup_k (1 + |k|)^s |a_k| < ∞` for every
  `s ∈ ℕ` give rapid decay (`IsRapidDecay`);
* `isRapidDecay_torusFourierCoeff`: the coefficients of a smooth `ℤⁿ`-periodic function decay
  rapidly.

The Fourier layer (`StationaryKFP.Torus.FourierBasic`, this module,
`StationaryKFP.Torus.FourierUniqueness` and `StationaryKFP.Torus.FourierSeries`) and its Galerkin
limit (`StationaryKFP.Macroscopic.GalerkinLimit`) are the Lean-only route "Fredholm or Galerkin
existence for the `u` companion" of ruling R6. They replace the Krein–Rutman theorem and elliptic
regularity cited at l.232–237, and nothing assumes either.

The integration by parts applies `integral_fderiv_eq_zero_of_isPeriodic`
(`StationaryKFP.Torus.IntegrationByParts`) to the real and imaginary parts of `e_{−k} f`. The
lattice sum is `ZLattice.summable_norm_rpow` for the lattice `ℤⁿ ⊆ ℝⁿ` of
`StationaryKFP.Torus.Lattice`. The rapid decay integrates by parts `j` times along each
coordinate direction, and bounds the result by the trivial bound `norm_torusFourierCoeff_le` and
the sup bound `IsPeriodic.exists_norm_le` of a continuous periodic function.
-/

public section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Integration by parts for Fourier coefficients -/

/-- The derivative of `ℓ ∘ g` for a continuous `ℝ`-linear `ℓ : ℂ → ℝ`. -/
private theorem fderiv_clm_comp_apply {g : Vec n → ℂ} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) (ℓ : ℂ →L[ℝ] ℝ) (w : Vec n) :
    fderiv ℝ (fun y => ℓ (g y)) x w = ℓ (fderiv ℝ g x w) := by
  have h : HasFDerivAt (fun y => ℓ (g y)) (ℓ.comp (fderiv ℝ g x)) x :=
    ℓ.hasFDerivAt.comp x hg.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Complex integration by parts on the torus: `∫_{𝕋ⁿ} ∂_v h = 0` for a `C¹` periodic
`h : ℝⁿ → ℂ`, from the real case applied to the real and imaginary parts. -/
private theorem integral_fderiv_eq_zero_of_isPeriodic_complex {h : Vec n → ℂ} (hh : ContDiff ℝ 1 h)
    (hper : IsPeriodic h) (v : Vec n) : ∫ x, fderiv ℝ h x v ∂torusVolume = 0 := by
  have hd : ∀ x, DifferentiableAt ℝ h x := fun x => (hh.differentiable one_ne_zero) x
  have hint : Integrable (fun x => fderiv ℝ h x v) torusVolume :=
    integrable_torusVolume_of_continuous ((hh.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ (∫ x, fderiv ℝ h x v ∂torusVolume) = 0 := by
    intro ℓ
    have h1 := integral_fderiv_eq_zero_of_isPeriodic (f := fun x => ℓ (h x))
      (ℓ.contDiff.comp hh) (fun z x => by simp only [hper z x]) v
    simp only [fderiv_clm_comp_apply (hd _) ℓ] at h1
    rw [← ℓ.integral_comp_comm hint]
    exact h1
  apply Complex.ext
  · simpa using key Complex.reCLM
  · simpa using key Complex.imCLM

/-- `⟨k, eᵢ⟩ = kᵢ`. -/
private theorem inner_latticeVec_single (k : Fin n → ℤ) (i : Fin n) :
    ⟪latticeVec k, EuclideanSpace.single i (1 : ℝ)⟫ = (k i : ℝ) := by
  simp [latticeVec, EuclideanSpace.inner_single_right]

/-- **Integration by parts for Fourier coefficients** (infrastructure, no graph node): for a `C¹`
`ℤⁿ`-periodic `f : ℝⁿ → ℂ`, every `i` and every `k ∈ ℤⁿ`, `(∂ᵢf)^(k) = 2πi kᵢ f̂(k)`. Route:
`e_{−k} ∂ᵢf = ∂ᵢ(e_{−k} f) + 2πi kᵢ e_{−k} f` (`fderiv_torusFourier_apply`), and
`∫_{𝕋ⁿ} ∂ᵢ(e_{−k} f) = 0` by `integral_fderiv_eq_zero_of_isPeriodic` (`Torus/IntegrationByParts`)
applied to the real and imaginary parts of the periodic `C¹` function `e_{−k} f`. -/
theorem torusFourierCoeff_fderiv_single {f : Vec n → ℂ} (hf : ContDiff ℝ 1 f)
    (hf_per : IsPeriodic f) (i : Fin n) (k : Fin n → ℤ) :
    torusFourierCoeff (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) k =
      2 * Real.pi * Complex.I * (k i : ℂ) * torusFourierCoeff f k := by
  set v : Vec n := EuclideanSpace.single i 1
  have he : ContDiff ℝ 1 (torusFourier (-k)) := (contDiff_torusFourier (-k)).of_le (by simp)
  have hprod : ContDiff ℝ 1 fun x => torusFourier (-k) x * f x := he.mul hf
  have hper : IsPeriodic fun x => torusFourier (-k) x * f x := fun z x => by
    show torusFourier (-k) (x + latticeVec z) * f (x + latticeVec z) = _
    rw [isPeriodic_torusFourier (-k) z x, hf_per z x]
  have hD : ∀ x, fderiv ℝ (fun y => torusFourier (-k) y * f y) x v =
      -(2 * Real.pi * Complex.I * (k i : ℂ)) * (torusFourier (-k) x * f x) +
        torusFourier (-k) x * fderiv ℝ f x v := by
    intro x
    have hfx : DifferentiableAt ℝ f x := (hf.differentiable one_ne_zero) x
    have hex : DifferentiableAt ℝ (torusFourier (-k)) x := (he.differentiable one_ne_zero) x
    rw [show (fun y => torusFourier (-k) y * f y) = torusFourier (-k) * f from rfl,
      (hex.hasFDerivAt.mul hfx.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_torusFourier_apply, inner_latticeVec_single]
    simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_intCast]
    ring
  have h0 := integral_fderiv_eq_zero_of_isPeriodic_complex hprod hper v
  simp only [hD] at h0
  have hc1 : Continuous fun x => torusFourier (-k) x * f x :=
    (contDiff_torusFourier (-k)).continuous.mul hf.continuous
  have hc2 : Continuous fun x => torusFourier (-k) x * fderiv ℝ f x v :=
    (contDiff_torusFourier (-k)).continuous.mul
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  rw [integral_add ((integrable_torusVolume_of_continuous hc1).const_mul _)
    (integrable_torusVolume_of_continuous hc2), integral_const_mul] at h0
  show ∫ x, torusFourier (-k) x * fderiv ℝ f x v ∂torusVolume =
    2 * Real.pi * Complex.I * (k i : ℂ) * ∫ x, torusFourier (-k) x * f x ∂torusVolume
  linear_combination h0

/-! ## Lattice sums -/

/-- `Σ_{k ∈ ℤⁿ} |k|^r < ∞` for `r < −n` (the term `k = 0` is `0 ^ r = 0`), from the lattice sum
`ZLattice.summable_norm_rpow` transferred along `latticeEquiv`. -/
private theorem summable_norm_latticeVec_rpow {r : ℝ} (hr : r < -(n : ℝ)) :
    Summable fun k : Fin n → ℤ => ‖latticeVec k‖ ^ r := by
  have hL : Summable fun z : Submodule.span ℤ (Set.range (stdBasis n)) => ‖(z : Vec n)‖ ^ r := by
    have h := ZLattice.summable_norm_rpow (Submodule.span ℤ (Set.range (stdBasis n))) r
    rw [ZLattice.rank ℝ] at h
    simpa using h (by simpa using hr)
  have hL' : Summable fun z : lattice n => ‖(z : Vec n)‖ ^ r := hL
  exact (latticeEquiv (n := n)).summable_iff.2 hL'

/-- **Lattice sums** (infrastructure, no graph node): `Σ_{k ∈ ℤⁿ} (1 + |k|)^{−p} < ∞` for
`p > n`. Route: `ZLattice.summable_norm_rpow` (`Mathlib/Algebra/Module/ZLattice/Summable.lean`)
for the lattice `ℤⁿ ⊆ ℝⁿ` of `Torus/Lattice` (`lattice`, `latticeEquiv`), with
`(1 + |k|)^{−p} ≤ |k|^{−p}` for `k ≠ 0`; or a product bound over the coordinates. -/
theorem summable_one_add_norm_latticeVec_rpow_neg {p : ℝ} (hp : (n : ℝ) < p) :
    Summable fun k : Fin n → ℤ => (1 + ‖latticeVec k‖) ^ (-p) := by
  have hZ := summable_norm_latticeVec_rpow (n := n) (r := -p) (by linarith)
  refine Summable.of_norm_bounded_eventually hZ ?_
  have hfin : {k : Fin n → ℤ | k = 0}.Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hk0 : k ≠ 0 := hk
  have hpos : 0 < ‖latticeVec k‖ := by
    rw [norm_pos_iff]
    intro h
    apply hk0
    funext i
    have := congrArg (fun v : Vec n => v i) h
    simpa [latticeVec] using this
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

/-- **Weighted sup bounds give rapid decay** (infrastructure, no graph node): if
`sup_k (1 + |k|)^s |a_k| < ∞` for every `s ∈ ℕ`, then `a` decays rapidly. Route: for each `s`,
`(1 + |k|)^s |a_k| ≤ C_{s+n+1} (1 + |k|)^{−(n+1)}`, and the lattice sum with `p = n + 1`. -/
theorem isRapidDecay_of_forall_bound {a : (Fin n → ℤ) → ℂ}
    (ha : ∀ s : ℕ, ∃ C, ∀ k, (1 + ‖latticeVec k‖) ^ s * ‖a k‖ ≤ C) : IsRapidDecay a := by
  intro s
  obtain ⟨C, hC⟩ := ha (s + (n + 1))
  have hsum := summable_one_add_norm_latticeVec_rpow_neg (n := n) (p := (n + 1 : ℕ))
    (by push_cast; linarith)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hsum.mul_left C)
  have h1 : 0 < 1 + ‖latticeVec k‖ := by positivity
  have e : (1 + ‖latticeVec k‖) ^ s * ‖a k‖ = (1 + ‖latticeVec k‖) ^ (-((n + 1 : ℕ) : ℝ)) *
      ((1 + ‖latticeVec k‖) ^ (s + (n + 1)) * ‖a k‖) := by
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, pow_add]
    field_simp
    ring
  rw [e, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC k) (by positivity)

/-! ## Rapid decay of the coefficients of a smooth periodic function -/

/-- The partial derivative `∂ᵢ`. -/
private noncomputable def partialDeriv (i : Fin n) (g : Vec n → ℂ) : Vec n → ℂ :=
  fun x => fderiv ℝ g x (EuclideanSpace.single i 1)

/-- `∂ᵢ g` is smooth when `g` is. -/
private theorem contDiff_partialDeriv (i : Fin n) {g : Vec n → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (partialDeriv i g) :=
  (contDiff_infty_iff_fderiv.1 hg).2.clm_apply contDiff_const

/-- `∂ᵢ g` is `ℤⁿ`-periodic when `g` is. -/
private theorem isPeriodic_partialDeriv (i : Fin n) {g : Vec n → ℂ} (hg : IsPeriodic g) :
    IsPeriodic (partialDeriv i g) := fun z x => by
  show fderiv ℝ g (x + latticeVec z) _ = fderiv ℝ g x _
  rw [hg.isPeriodic_fderiv z x]

/-- The iterates `∂ᵢ^j f` of a smooth periodic `f` are smooth and periodic, with coefficients
`(∂ᵢ^j f)^(k) = (2πi kᵢ)^j f̂(k)`. -/
private theorem iterate_partialDeriv (i : Fin n) {f : Vec n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hf_per : IsPeriodic f) (j : ℕ) :
    ContDiff ℝ ∞ ((partialDeriv i)^[j] f) ∧ IsPeriodic ((partialDeriv i)^[j] f) ∧
      ∀ k, torusFourierCoeff ((partialDeriv i)^[j] f) k =
        (2 * Real.pi * Complex.I * (k i : ℂ)) ^ j * torusFourierCoeff f k := by
  induction j with
  | zero => exact ⟨hf, hf_per, fun k => by simp⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨contDiff_partialDeriv i h1, isPeriodic_partialDeriv i h2, fun k => ?_⟩
    rw [show partialDeriv i ((partialDeriv i)^[j] f) = fun x =>
      fderiv ℝ ((partialDeriv i)^[j] f) x (EuclideanSpace.single i 1) from rfl,
      torusFourierCoeff_fderiv_single (h1.of_le (by simp)) h2 i k, h3 k]
    ring

/-- The per-direction bound `|kᵢ|^j |f̂(k)| ≤ C`, from `(2π |kᵢ|)^j |f̂(k)| ≤ sup |∂ᵢ^j f|`. -/
private theorem exists_bound_dir {f : Vec n → ℂ} (hf : ContDiff ℝ ∞ f) (hf_per : IsPeriodic f)
    (i : Fin n) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k : Fin n → ℤ, |(k i : ℝ)| ^ j * ‖torusFourierCoeff f k‖ ≤ C := by
  obtain ⟨h1, h2, h3⟩ := iterate_partialDeriv i hf hf_per j
  obtain ⟨C, hC⟩ := h2.exists_norm_le h1.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hpi : 0 < (2 * Real.pi) ^ j := by positivity
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, fun k => ?_⟩
  have hb := norm_torusFourierCoeff_le hC k
  rw [h3 k, norm_mul, norm_pow] at hb
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)‖ = 2 * Real.pi * |(k i : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_intCast]
    ring
  rw [hn, mul_pow] at hb
  rw [le_div_iff₀ hpi]
  nlinarith [hb]

/-- **The coefficients of a smooth periodic function decay rapidly** (infrastructure, no graph
node): for a smooth `ℤⁿ`-periodic `f : ℝⁿ → ℂ`, `f̂` decays rapidly. Route: integrating by parts
`j` times in the direction `eᵢ`, `(2π |kᵢ|)^j |f̂(k)| = |(∂ᵢ^j f)^(k)| ≤ sup |∂ᵢ^j f|`
(`norm_torusFourierCoeff_le`; `∂ᵢ^j f` is continuous and periodic, so bounded,
`IsPeriodic.exists_norm_le`); then `1 + |k| ≤ (n + 1) max(1, maxᵢ |kᵢ|)` and
`isRapidDecay_of_forall_bound`. -/
theorem isRapidDecay_torusFourierCoeff {f : Vec n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hf_per : IsPeriodic f) : IsRapidDecay (torusFourierCoeff f) := by
  refine isRapidDecay_of_forall_bound fun s => ?_
  choose C hC0 hC using exists_bound_dir hf hf_per
  -- The constant: the sum over the directions, and the term `k = 0`.
  refine ⟨max (∑ i, ((n : ℝ) + 1) ^ s * C i s) (‖torusFourierCoeff f 0‖), fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk
    have : ‖latticeVec (0 : Fin n → ℤ)‖ = 0 := by
      rw [norm_eq_zero]
      ext i
      simp [latticeVec]
    rw [this, add_zero, one_pow, one_mul]
    exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 hk
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |(k i : ℝ)|) hne
    have h1 : 1 ≤ |(k i₀ : ℝ)| := by
      refine le_trans ?_ (hi₀ i₁ (Finset.mem_univ _))
      have : (1 : ℤ) ≤ |k i₁| := Int.one_le_abs hi₁
      exact_mod_cast this
    have hnorm : ‖latticeVec k‖ ≤ n * |(k i₀ : ℝ)| := by
      have hsq : ‖latticeVec k‖ ^ 2 ≤ (n * |(k i₀ : ℝ)|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i, (latticeVec k i) ^ 2 ≤ ∑ _i : Fin n, |(k i₀ : ℝ)| ^ 2 :=
              Finset.sum_le_sum fun i _ => by
                rw [show (latticeVec k i) = (k i : ℝ) from rfl, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
          _ = n * |(k i₀ : ℝ)| ^ 2 := by simp
          _ ≤ (n * |(k i₀ : ℝ)|) ^ 2 := by
              rw [mul_pow]
              have hn1 : (1 : ℝ) ≤ n := by
                have : 0 < n := Fin.pos i₁
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have hle : 1 + ‖latticeVec k‖ ≤ (n + 1) * |(k i₀ : ℝ)| := by nlinarith
    calc (1 + ‖latticeVec k‖) ^ s * ‖torusFourierCoeff f k‖
        ≤ ((n + 1) * |(k i₀ : ℝ)|) ^ s * ‖torusFourierCoeff f k‖ := by
          gcongr
      _ = ((n : ℝ) + 1) ^ s * (|(k i₀ : ℝ)| ^ s * ‖torusFourierCoeff f k‖) := by
          rw [mul_pow]; ring
      _ ≤ ((n : ℝ) + 1) ^ s * C i₀ s := by gcongr; exact hC i₀ s k
      _ ≤ ∑ i, ((n : ℝ) + 1) ^ s * C i s :=
          Finset.single_le_sum (f := fun i => ((n : ℝ) + 1) ^ s * C i s)
            (fun i _ => by have := hC0 i s; positivity) (Finset.mem_univ i₀)

end StationaryKFP
