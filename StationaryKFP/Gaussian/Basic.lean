/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The standard Gaussian

Basic facts about the standard Gaussian `M(y) = (2π)^{-n/2} e^{-|y|²/2}` (`maxwellian`): its
derivative, the divergence and Laplacian identities behind the local Maxwellian, positivity,
smoothness, total mass one, and finiteness of all polynomial moments. These lemmas were first proved
in `StationaryKFP.Examples.ConstantFlow` when the definitions were approved (2026-11-10).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## The standard Gaussian -/

theorem hasFDerivAt_maxwellian (y : Vec n) :
    HasFDerivAt maxwellian (-(maxwellian y) • innerSL ℝ y) y := by
  have h := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).exp).const_mul
    ((2 * Real.pi) ^ (-(n : ℝ) / 2))
  convert h using 1
  · funext z
    simp only [maxwellian]
    ring_nf
  · ext h'
    simp [maxwellian, innerSL_apply_apply]
    ring_nf

theorem hasFDerivAt_maxwellian_shift (b₀ v : Vec n) :
    HasFDerivAt (fun v : Vec n => maxwellian (v - b₀))
      (-(maxwellian (v - b₀)) • innerSL ℝ (v - b₀)) v := by
  have h := (hasFDerivAt_maxwellian (v - b₀)).comp v (hasFDerivAt_sub_const (𝕜 := ℝ) b₀)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

theorem divergence_maxwellian_drift (b₀ v : Vec n) :
    divergence (fun v' : Vec n => maxwellian (v' - b₀) • (b₀ - v')) v =
      ∑ i : Fin n, (maxwellian (v - b₀) * ((v - b₀) i) ^ 2 - maxwellian (v - b₀)) := by
  have h : HasFDerivAt (fun v' : Vec n => maxwellian (v' - b₀) • (b₀ - v')) _ v :=
    (hasFDerivAt_maxwellian_shift b₀ v).smul ((hasFDerivAt_id v).const_sub b₀)
  simp only [divergence]
  rw [h.fderiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  ring

theorem laplacian_maxwellian_shift (b₀ v : Vec n) :
    Δ (fun v' : Vec n => maxwellian (v' - b₀)) v =
      ∑ i : Fin n, (maxwellian (v - b₀) * ((v - b₀) i) ^ 2 - maxwellian (v - b₀)) := by
  have hD : fderiv ℝ (fun v : Vec n => maxwellian (v - b₀)) =
      fun v => -(maxwellian (v - b₀)) • innerSL ℝ (v - b₀) :=
    funext fun v => (hasFDerivAt_maxwellian_shift b₀ v).fderiv
  have hL : HasFDerivAt (fun v : Vec n => innerSL ℝ (v - b₀))
      ((innerSL ℝ : Vec n →L[ℝ] Vec n →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ (Vec n))) v :=
    (innerSL ℝ : Vec n →L[ℝ] Vec n →L[ℝ] ℝ).hasFDerivAt.comp v (hasFDerivAt_sub_const (𝕜 := ℝ) b₀)
  have h2 : HasFDerivAt (fun v : Vec n => -(maxwellian (v - b₀)) • innerSL ℝ (v - b₀)) _ v :=
    (hasFDerivAt_maxwellian_shift b₀ v).neg.smul hL
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, hD, h2.fderiv]
  simp [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right]
  ring

theorem integral_maxwellian : ∫ y : Vec n, maxwellian y = 1 := by
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec n) (b := 1 / 2) (by norm_num)
  simp only [finrank_euclideanSpace_fin] at hg
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ∫ y : Vec n, maxwellian y
      = (2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ y : Vec n, Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by
        rw [← integral_const_mul]
        congr 1; funext y; simp only [maxwellian]; ring_nf
    _ = 1 := by
        rw [hg, show Real.pi / (1 / 2) = 2 * Real.pi by ring, neg_div,
          Real.rpow_neg hpos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']

/-- `(1 + t)^k e^{-t²/2} ≤ (k + 1)^k e^{1/2}` for `t ≥ 0`. -/
theorem one_add_pow_mul_exp_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ k * Real.exp (-t ^ 2 / 2) ≤ ((k : ℝ) + 1) ^ k * Real.exp (1 / 2) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 + t ≤ ((k : ℝ) + 1) * Real.exp (t / ((k : ℝ) + 1)) := by
    have := Real.add_one_le_exp (t / ((k : ℝ) + 1))
    have h2 : t + ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * Real.exp (t / ((k : ℝ) + 1)) := by
      calc t + ((k : ℝ) + 1) = ((k : ℝ) + 1) * (t / ((k : ℝ) + 1) + 1) := by field_simp
        _ ≤ _ := by gcongr
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h3 : (1 + t) ^ k ≤ ((k : ℝ) + 1) ^ k * Real.exp t := by
    calc (1 + t) ^ k ≤ (((k : ℝ) + 1) * Real.exp (t / ((k : ℝ) + 1))) ^ k := by
          gcongr
      _ = ((k : ℝ) + 1) ^ k * Real.exp ((k : ℝ) * (t / ((k : ℝ) + 1))) := by
          rw [mul_pow, ← Real.exp_nat_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * Real.exp t := by
          gcongr
          rw [mul_div_assoc']
          rw [div_le_iff₀ hk]
          nlinarith
  calc (1 + t) ^ k * Real.exp (-t ^ 2 / 2)
      ≤ ((k : ℝ) + 1) ^ k * Real.exp t * Real.exp (-t ^ 2 / 2) := by gcongr
    _ = ((k : ℝ) + 1) ^ k * Real.exp (t + -t ^ 2 / 2) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ ((k : ℝ) + 1) ^ k * Real.exp (1 / 2) := by
        gcongr
        nlinarith [sq_nonneg (t - 1)]

/-- Gaussian moments are finite: `(1 + |y|)^m M(y)` is integrable on `ℝⁿ`. -/
theorem integrable_one_add_norm_pow_mul_maxwellian (m : ℕ) :
    Integrable (fun y : Vec n => (1 + ‖y‖) ^ m * maxwellian y) := by
  set K : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  set C : ℝ := (((m + n + 1 : ℕ) : ℝ) + 1) ^ (m + n + 1) * Real.exp (1 / 2)
  have hint : Integrable (fun y : Vec n => (1 + ‖y‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm (by simp)
  have hM : Continuous (maxwellian : Vec n → ℝ) := by unfold maxwellian; fun_prop
  refine (hint.const_mul (K * C)).mono'
    (((continuous_const.add continuous_norm).pow m).mul hM).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hK : 0 ≤ K := by positivity
  have hb := one_add_pow_mul_exp_le (m + n + 1) (norm_nonneg y)
  have hsplit : (1 + ‖y‖) ^ m =
      (1 + ‖y‖) ^ (m + n + 1) * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by
    rw [Real.rpow_neg hy.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← div_eq_mul_inv, ← Real.rpow_sub hy]
    congr 1; push_cast; ring
  rw [Real.norm_of_nonneg (by unfold maxwellian; positivity), hsplit]
  have hr : 0 ≤ (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by positivity
  calc (1 + ‖y‖) ^ (m + n + 1) * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * maxwellian y
      = K * ((1 + ‖y‖) ^ (m + n + 1) * Real.exp (-‖y‖ ^ 2 / 2)) *
          (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by simp only [maxwellian, K]; ring
    _ ≤ K * C * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by gcongr

theorem maxwellian_pos (y : Vec n) : 0 < maxwellian y := by unfold maxwellian; positivity

theorem contDiff_maxwellian : ContDiff ℝ ∞ (maxwellian : Vec n → ℝ) := by
  unfold maxwellian
  exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const 2).exp)

end StationaryKFP
