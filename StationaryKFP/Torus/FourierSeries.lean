/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import StationaryKFP.Torus.IntegrationByParts
import StationaryKFP.Torus.L2NormIntegral
import StationaryKFP.Torus.Basic

/-!
# Fourier series on the cell: synthesis

Part of the existence proof of `u_ε`, which constructs the normalized solution of
`eq:stationary-approx` of `main-ndim-projection.tex` (commit `1f1676f`, l.228–232). This module is
infrastructure, with no graph node. For the characters `e_k(x) = exp(2πi ⟨k, x⟩)` and the series
`u = Σ_k a_k e_k` of `StationaryKFP.Torus.FourierBasic`, it proves:

* `integral_torusFourier`: orthogonality, `∫_{𝕋ⁿ} e_k = 1` for `k = 0` and `0` otherwise;
* `torusFourierCoeff_torusFourier_mul`: the shift rule `(e_m g)^(k) = ĝ(k − m)`;
* `isPeriodic_torusFourierSeries`: `u` is `ℤⁿ`-periodic, for every `a`;
* `contDiff_torusFourierSeries`: `u` is smooth when `a` decays rapidly;
* `torusFourierCoeff_torusFourierSeries_mul`: `(u g)^(k) = Σ_m a_m ĝ(k − m)` when
  `Σ_m |a_m| < ∞` and `g` is integrable on the cell;
* `torusFourierCoeff_torusFourierSeries`: `û = a` when `Σ_k |a_k| < ∞`.

The Fourier layer (this module, `StationaryKFP.Torus.FourierCoefficients` and
`StationaryKFP.Torus.FourierUniqueness`) and the Galerkin limit
(`StationaryKFP.Macroscopic.GalerkinLimit`) are the Lean-only route "Fredholm or Galerkin
existence for the `u` companion" of ruling R6. They replace the Krein–Rutman theorem and elliptic
regularity cited at l.232–237, and nothing assumes either. In particular,
`contDiff_torusFourierSeries` replaces, on the Lean route, the edge `ext:elliptic-regularity` of the
graph node `sec:intro.stationary-densities#approx-smooth` (l.236–237): a Fourier series whose
coefficients decay rapidly is smooth.

The proofs. Orthogonality: `e_k = (2πi kᵢ)⁻¹ ∂ᵢ e_k` for `kᵢ ≠ 0`, and the periodic integration
by parts `integral_fderiv_eq_zero_of_isPeriodic` on the real and imaginary parts. Smoothness:
`contDiff_tsum` with the character bound `‖D^j e_k‖ ≤ (2π |k|)^j`. Products: the exchange of `∫`
and `Σ` (`MeasureTheory.integral_tsum_of_summable_integral_norm`), then the shift rule.
-/

public section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Orthogonality and the shift rule -/

/-- The derivative of `ℓ ∘ g` for a continuous `ℝ`-linear `ℓ : ℂ → ℝ`. -/
private theorem fderiv_clm_comp_apply {g : Vec n → ℂ} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) (ℓ : ℂ →L[ℝ] ℝ) (w : Vec n) :
    fderiv ℝ (fun y => ℓ (g y)) x w = ℓ (fderiv ℝ g x w) := by
  have h : HasFDerivAt (fun y => ℓ (g y)) (ℓ.comp (fderiv ℝ g x)) x :=
    ℓ.hasFDerivAt.comp x hg.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The periodic integration by parts `∫_{𝕋ⁿ} ∂_v h = 0` for a complex `C¹` `ℤⁿ`-periodic `h`,
from the real case on the real and imaginary parts. -/
private theorem integral_fderiv_eq_zero_of_isPeriodic_complex {h : Vec n → ℂ}
    (hh : ContDiff ℝ 1 h) (hper : IsPeriodic h) (v : Vec n) :
    ∫ x, fderiv ℝ h x v ∂torusVolume = 0 := by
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

/-- **Orthogonality of the characters** (infrastructure, no graph node): `∫_{𝕋ⁿ} e_k = 1` for
`k = 0` and `0` otherwise. Route: for `k ≠ 0` pick `i` with `kᵢ ≠ 0`; then
`e_k = (2πi kᵢ)⁻¹ ∂ᵢ e_k` (`fderiv_torusFourier_apply`), and `∫_{𝕋ⁿ} ∂ᵢ e_k = 0` by
`integral_fderiv_eq_zero_of_isPeriodic` on the real and imaginary parts; or Fubini over the
cube. -/
theorem integral_torusFourier (k : Fin n → ℤ) :
    ∫ x, torusFourier k x ∂torusVolume = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    have h1 : (torusVolume : Measure (Vec n)).real univ = 1 := by
      rw [measureReal_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one]
    simp only [torusFourier_zero, integral_const, h1, one_smul]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have hki : (k i : ℂ) ≠ 0 := by exact_mod_cast hi
    have hc : (2 * Real.pi * Complex.I * (k i : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hki, this, Complex.I_ne_zero]
    have h0 := integral_fderiv_eq_zero_of_isPeriodic_complex
      ((contDiff_torusFourier k).of_le (by simp)) (isPeriodic_torusFourier k)
      (EuclideanSpace.single i 1)
    simp only [fderiv_torusFourier_apply] at h0
    have hin : ⟪latticeVec k, EuclideanSpace.single i (1 : ℝ)⟫ = (k i : ℝ) := by
      simp [latticeVec, EuclideanSpace.inner_single_right]
    simp only [hin, Complex.ofReal_intCast] at h0
    rw [integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hc

/-- **The shift rule** `(e_m g)^(k) = ĝ(k − m)` (infrastructure, no graph node), for every
`g : ℝⁿ → ℂ`: the integrands agree, since `e_{−k} e_m = e_{−(k−m)}` (`torusFourier_add`). -/
theorem torusFourierCoeff_torusFourier_mul (m : Fin n → ℤ) (g : Vec n → ℂ) (k : Fin n → ℤ) :
    torusFourierCoeff (fun x => torusFourier m x * g x) k = torusFourierCoeff g (k - m) := by
  show ∫ x, torusFourier (-k) x * (torusFourier m x * g x) ∂torusVolume =
    ∫ x, torusFourier (-(k - m)) x * g x ∂torusVolume
  congr 1
  funext x
  rw [show -(k - m) = -k + m by abel, torusFourier_add]
  ring

/-! ## Periodicity and smoothness of the series -/

/-- **The Fourier series is periodic** (infrastructure, no graph node), for every `a`: each term
is (`isPeriodic_torusFourier`), so the two `tsum`s have the same terms. -/
theorem isPeriodic_torusFourierSeries (a : (Fin n → ℤ) → ℂ) :
    IsPeriodic (torusFourierSeries a) := fun z x => by
  show ∑' k, a k * torusFourier k (x + latticeVec z) = ∑' k, a k * torusFourier k x
  simp only [isPeriodic_torusFourier _ z x]

/-- The iterated derivatives of `t ↦ exp (c t)` in the real variable `t`:
`(d/dt)^j exp (c t) = c^j exp (c t)`. -/
private theorem iteratedDeriv_exp_mul_ofReal (c : ℂ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => Complex.exp (c * t)) =
      fun t : ℝ => c ^ j * Complex.exp (c * t) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * t) * (c * 1)) t :=
      (((hasDerivAt_id t).ofReal_comp).const_mul c).cexp
    rw [deriv_const_mul _ h.differentiableAt, h.deriv]
    ring

/-- The character bound `‖D^j e_k(x)‖ ≤ (2π |k|)^j`, from `e_k = (t ↦ exp (2πi t)) ∘ ⟨k, ·⟩`. -/
private theorem norm_iteratedFDeriv_torusFourier_le (k : Fin n → ℤ) (j : ℕ) (x : Vec n) :
    ‖iteratedFDeriv ℝ j (torusFourier k) x‖ ≤ (2 * Real.pi * ‖latticeVec k‖) ^ j := by
  set c : ℂ := 2 * Real.pi * Complex.I
  set f : ℝ → ℂ := fun t => Complex.exp (c * t)
  set g : Vec n →L[ℝ] ℝ := innerSL ℝ (latticeVec k)
  have hfg : torusFourier k = f ∘ g := rfl
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  rw [hfg, g.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_mul_ofReal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, innerSL_apply_norm, norm_mul, norm_pow]
  have h1 : ‖Complex.exp (c * ↑(g x))‖ = 1 := norm_torusFourier k x
  have h2 : ‖c‖ = 2 * Real.pi := by
    simp [c, Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [h1, h2, mul_one, ← mul_pow]

/-- The bound `contDiff_tsum` needs, for one term:
`‖D^j (c e_k)(x)‖ ≤ (2π)^j (1 + |k|)^j |c|`. -/
private theorem norm_iteratedFDeriv_const_mul_torusFourier_le (c : ℂ) (k : Fin n → ℤ) (j : ℕ)
    (x : Vec n) :
    ‖iteratedFDeriv ℝ j (fun y => c * torusFourier k y) x‖ ≤
      (2 * Real.pi) ^ j * ((1 + ‖latticeVec k‖) ^ j * ‖c‖) := by
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := j) (a := c) (f := torusFourier k)
    (x := x) ((contDiff_torusFourier k).contDiffAt.of_le (by exact_mod_cast le_top))
  simp only [smul_eq_mul] at h
  rw [h, norm_smul]
  have h1 := norm_iteratedFDeriv_torusFourier_le k j x
  have h2 : (2 * Real.pi * ‖latticeVec k‖) ^ j ≤ (2 * Real.pi) ^ j * (1 + ‖latticeVec k‖) ^ j := by
    rw [← mul_pow]
    gcongr
    linarith
  calc ‖c‖ * ‖iteratedFDeriv ℝ j (torusFourier k) x‖
      ≤ ‖c‖ * ((2 * Real.pi) ^ j * (1 + ‖latticeVec k‖) ^ j) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
    _ = (2 * Real.pi) ^ j * ((1 + ‖latticeVec k‖) ^ j * ‖c‖) := by ring

/-- **The Fourier series of rapidly decaying coefficients is smooth** (infrastructure, no graph
node; it replaces the edge `ext:elliptic-regularity` of
`sec:intro.stationary-densities#approx-smooth`, l.236–237). Route: `contDiff_tsum`
(`Mathlib/Analysis/Calculus/SmoothSeries.lean`) at `N = ∞` with
`‖iteratedFDeriv ℝ j (a_k e_k) x‖ ≤ |a_k| (2π |k|)^j`, which follows from
`e_k = (t ↦ exp (2πi t)) ∘ ⟨k, ·⟩` (`ContinuousLinearMap.iteratedFDeriv_comp_right`, and an
induction `iteratedDeriv j (fun t : ℝ => exp (c * t)) = fun t => c ^ j * exp (c * t)` for the
real variable `t`), with `iteratedFDeriv_const_smul_apply'` for the factor `a_k`; and
`(2π |k|)^j ≤ (2π)^j (1 + |k|)^j`, summable against `|a_k|` by `IsRapidDecay a`. -/
theorem contDiff_torusFourierSeries {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay a) :
    ContDiff ℝ ∞ (torusFourierSeries a) := by
  show ContDiff ℝ ∞ fun x => ∑' k, a k * torusFourier k x
  exact contDiff_tsum (fun k => contDiff_const.mul (contDiff_torusFourier k))
    (fun j _ => (ha j).mul_left ((2 * Real.pi) ^ j))
    (fun j k x _ => norm_iteratedFDeriv_const_mul_torusFourier_le (a k) k j x)

/-! ## The coefficients of the series -/

/-- **The coefficients of a product with a Fourier series** (infrastructure, no graph node): for
`Σ_m |a_m| < ∞` and `g` integrable on the cell, `(u g)^(k) = Σ_m a_m ĝ(k − m)` with
`u = Σ_m a_m e_m`. Route: exchange `∫` and `Σ_m`
(`MeasureTheory.integral_tsum_of_summable_integral_norm`; `∫ |a_m e_{−k} e_m g| = |a_m| ∫ |g|`),
then the shift rule. -/
theorem torusFourierCoeff_torusFourierSeries_mul {a : (Fin n → ℤ) → ℂ}
    (ha : Summable fun k => ‖a k‖) {g : Vec n → ℂ} (hg : Integrable g torusVolume)
    (k : Fin n → ℤ) :
    torusFourierCoeff (fun x => torusFourierSeries a x * g x) k =
      ∑' m, a m * torusFourierCoeff g (k - m) := by
  have hcont : ∀ m : Fin n → ℤ, Continuous fun x => torusFourier (-k) x * torusFourier m x :=
    fun m => (contDiff_torusFourier (-k)).continuous.mul (contDiff_torusFourier m).continuous
  set F : (Fin n → ℤ) → Vec n → ℂ := fun m x => a m * (torusFourier (-k) x * torusFourier m x *
    g x) with hF
  have hFint : ∀ m, Integrable (F m) torusVolume := by
    intro m
    refine (Integrable.bdd_mul (c := 1) hg (hcont m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)).const_mul (a m)
    rw [norm_mul, norm_torusFourier, norm_torusFourier, one_mul]
  have hFnorm : ∀ m, ∫ x, ‖F m x‖ ∂torusVolume = ‖a m‖ * ∫ x, ‖g x‖ ∂torusVolume := by
    intro m
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [hF, norm_mul, norm_torusFourier, one_mul]
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂torusVolume := by
    simp only [hFnorm]
    exact ha.mul_right _
  have hex := integral_tsum_of_summable_integral_norm hFint hsum
  have hlhs : (fun x => torusFourier (-k) x * (torusFourierSeries a x * g x)) =
      fun x => ∑' m, F m x := by
    funext x
    show torusFourier (-k) x * ((∑' m, a m * torusFourier m x) * g x) = _
    rw [← tsum_mul_right, ← tsum_mul_left]
    congr 1
    funext m
    simp only [hF]
    ring
  show ∫ x, torusFourier (-k) x * (torusFourierSeries a x * g x) ∂torusVolume = _
  rw [hlhs, ← hex]
  congr 1
  funext m
  simp only [hF]
  rw [integral_const_mul]
  congr 1
  rw [← torusFourierCoeff_torusFourier_mul m g k]
  show _ = ∫ x, torusFourier (-k) x * (torusFourier m x * g x) ∂torusVolume
  congr 1
  funext x
  ring

/-- **The coefficients of a Fourier series** (infrastructure, no graph node): for
`Σ_k |a_k| < ∞`, the coefficients of `Σ_k a_k e_k` are `a`. Route: the previous target at
`g = 1`, with `1̂(j) = ∫_{𝕋ⁿ} e_{−j}`, which is `1` at `j = 0` and `0` otherwise
(orthogonality). -/
theorem torusFourierCoeff_torusFourierSeries {a : (Fin n → ℤ) → ℂ}
    (ha : Summable fun k => ‖a k‖) : torusFourierCoeff (torusFourierSeries a) = a := by
  funext k
  have h := torusFourierCoeff_torusFourierSeries_mul ha (g := fun _ => (1 : ℂ))
    (integrable_const 1) k
  simp only [mul_one] at h
  rw [h]
  have h1 : ∀ j : Fin n → ℤ, torusFourierCoeff (fun _ => (1 : ℂ)) j = if j = 0 then 1 else 0 := by
    intro j
    show ∫ x, torusFourier (-j) x * 1 ∂torusVolume = _
    simp only [mul_one]
    rw [integral_torusFourier]
    simp only [neg_eq_zero]
  simp only [h1, sub_eq_zero]
  rw [tsum_eq_single k (fun m hm => by simp [Ne.symm hm])]
  simp

end StationaryKFP
