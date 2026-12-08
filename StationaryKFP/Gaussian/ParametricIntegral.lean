/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Gaussian.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation in `x` under the Gaussian velocity integral

The `x`-derivative of a Gaussian velocity average `x ↦ ∫ g(y) f(x, y) M(y) dy` is the Gaussian
average of `g ∂ₓf`. This is the differentiation under the integral sign that the proof of
`lem:T-structure` (graph node `lem:T-structure#polynomial-moment`, `main-ndim-projection.tex` at
commit `1f1676f`, l.1203–1222, proof l.1271–1276) performs when it moves `∇ₓ` out of the velocity
moments, and part of what l.2135–2136 calls classical ("all integrations by parts,
`x`-differentiations, and polynomial velocity moment pairings below are classical").

The hypotheses make the source's proviso "for which the integrations by parts are justified"
(l.1203) explicit: `f` is `C¹` on `ℝⁿ × ℝⁿ`, `f` and its derivative are bounded, uniformly in `x`,
by a function `G(y)` all of whose polynomial moments `∫ (1 + |y|)^N G M dy` are finite, and the
weight `g` is continuous with at most polynomial growth.
-/

public section

open MeasureTheory Filter Set

namespace StationaryKFP

variable {n : ℕ}

/-- **Differentiation under the Gaussian velocity integral** (graph node
`lem:T-structure#polynomial-moment`, `main-ndim-projection.tex` l.1203–1222 and proof
l.1271–1276; the `x`-differentiation of velocity moments of l.2135–2136). If `f` is `C¹`, `f`
and `Df` are bounded by `G(y)` uniformly in `x`, with `(1 + |y|)^N G M` integrable for every `N`,
and `g` is continuous of polynomial growth, then `x ↦ ∫ g(y) f(x, y) M(y) dy` is differentiable
with derivative `∫ g(y) M(y) ∂ₓf(x, y) dy`. -/
theorem hasFDerivAt_integral_mul_maxwellian {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y)
    {g : Vec n → ℝ} (hg : Continuous g)
    (hg_growth : ∃ K : ℝ, ∃ m : ℕ, ∀ y, |g y| ≤ K * (1 + ‖y‖) ^ m) (x : Vec n) :
    HasFDerivAt (fun x' => ∫ y, g y * f (x', y) * maxwellian y)
      (∫ y, (g y * maxwellian y) • fderiv ℝ (fun x' => f (x', y)) x) x := by
  obtain ⟨G₀, hG₀, hfG₀⟩ := hf_dom 0 zero_le_one
  obtain ⟨G₁, hG₁, hfG₁⟩ := hf_dom 1 le_rfl
  obtain ⟨K, m, hK⟩ := hg_growth
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hM : Continuous (maxwellian : Vec n → ℝ) := contDiff_maxwellian.continuous
  -- The partial derivative in `x` is the derivative of `f` restricted to the first factor.
  have hpart (x' y : Vec n) : HasFDerivAt (fun x'' => f (x'', y))
      ((fderiv ℝ f (x', y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x' :=
    (hfd (x', y)).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' y)
  have hpart_le (x' y : Vec n) : ‖fderiv ℝ (fun x'' => f (x'', y)) x'‖ ≤ G₁ y := by
    rw [(hpart x' y).fderiv]
    calc _ ≤ ‖fderiv ℝ f (x', y)‖ * ‖ContinuousLinearMap.inl ℝ (Vec n) (Vec n)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ f (x', y)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_inl_le_one ℝ _ _
      _ = ‖iteratedFDeriv ℝ 1 f (x', y)‖ := by rw [mul_one, norm_iteratedFDeriv_one]
      _ ≤ G₁ y := hfG₁ x' y
  have hcont : Continuous fun y => fderiv ℝ (fun x'' => f (x'', y)) x := by
    simp only [fun y => (hpart x y).fderiv]
    exact ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (bound := fun y => K * ((1 + ‖y‖) ^ m * G₁ y * maxwellian y))
    (F' := fun x' y => (g y * maxwellian y) • fderiv ℝ (fun x'' => f (x'', y)) x')
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun x' =>
      ((hg.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))).mul
        hM).aestronglyMeasurable) ?_ ((hg.mul hM).smul hcont).aestronglyMeasurable
    (ae_of_all _ fun y x' _ => ?_) ((hG₁ m).const_mul K) (ae_of_all _ fun y x' _ => ?_)
  · refine ((hG₀ m).const_mul K).mono'
      ((hg.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))).mul
        hM).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hf₀ : |f (x, y)| ≤ G₀ y := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hfG₀ x y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (maxwellian_pos y)]
    have h0 : 0 ≤ K * (1 + ‖y‖) ^ m := (abs_nonneg _).trans (hK y)
    calc |g y| * |f (x, y)| * maxwellian y
        ≤ (K * (1 + ‖y‖) ^ m) * G₀ y * maxwellian y := by
          gcongr
          all_goals first | exact hK y | exact hf₀ | exact h0 | exact (maxwellian_pos y).le
      _ = K * ((1 + ‖y‖) ^ m * G₀ y * maxwellian y) := by ring
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (maxwellian_pos y)]
    have hM0 : 0 ≤ maxwellian y := (maxwellian_pos y).le
    have h0 : 0 ≤ K * (1 + ‖y‖) ^ m * maxwellian y :=
      mul_nonneg ((abs_nonneg _).trans (hK y)) hM0
    calc |g y| * maxwellian y * ‖fderiv ℝ (fun x'' => f (x'', y)) x'‖
        ≤ (K * (1 + ‖y‖) ^ m) * maxwellian y * G₁ y := by
          gcongr
          all_goals first | exact hK y | exact hpart_le x' y
      _ = K * ((1 + ‖y‖) ^ m * G₁ y * maxwellian y) := by ring
  · have h := ((hpart x' y).const_mul (g y)).mul_const (maxwellian y)
    rw [(hpart x' y).fderiv]
    convert h using 1
    rw [smul_smul, mul_comm]

end StationaryKFP
