/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Gaussian.PhaseMeasure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.StdGaussian

/-!
# The Gaussian Poincaré inequality

The Gaussian Poincaré inequality with constant `1` for the standard Gaussian measure `M(y) dy` on
`ℝⁿ` (`gaussianVelocityMeasure`): for a `C¹` function `g` with `g` and `∇g` in `L²(M dy)`,
`∫ g² M dy − (∫ g M dy)² ≤ ∫ |∇g|² M dy`, and `∫ g² M dy ≤ ∫ |∇g|² M dy` when `∫ g M dy = 0`.
This is graph node `ext:BGL2014#gaussian-poincare`, the inequality for `M(y) dy` that
`main-ndim-projection.tex` (commit `1f1676f`, l.2205–2212) cites from Bakry, Gentil and Ledoux,
*Analysis and Geometry of Markov Diffusion Operators* (2014), and applies at each fixed `x`
(l.2212). The source names no function class; here it is `C¹` functions with `g, ∇g ∈ L²(M dy)`.

The proof is the rotation (interpolation) argument. Let `X, Y` be independent with law
`M(y) dy`, so that `(X, Y) ↦ (cos θ X + sin θ Y, −sin θ X + cos θ Y)` preserves the law of
`(X, Y)` (`IsGaussian.map_rotation_eq_self`, through `gaussianVelocityMeasure_eq_stdGaussian`).
The fundamental theorem of calculus along the arc `θ ↦ cos θ X + sin θ Y` and the directional
Gaussian integration by parts in `Y` give the covariance identity
`Var g = ∫₀^{π/2} sin θ E⟨∇g(cos θ X − sin θ Y), ∇g(X)⟩ dθ`. Since
`⟨a, b⟩ ≤ (|a|² + |b|²)/2` and `cos θ X − sin θ Y` has law `M(y) dy`, the inner expectation is at
most `E|∇g|²`, and `∫₀^{π/2} sin θ dθ = 1`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Gradient

namespace StationaryKFP

variable {n : ℕ}

local notation "γ" => (gaussianVelocityMeasure : Measure (Vec n))

/-! ### Rotation invariance of `M(y) dy ⊗ M(y) dy` -/

/-- The rotations of `ℝⁿ × ℝⁿ` preserve `M(y) dy ⊗ M(y) dy`. -/
private theorem measurePreserving_rotation (θ : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation θ) (Measure.prod γ γ) (Measure.prod γ γ) := by
  refine ⟨(ContinuousLinearMap.rotation θ).continuous.measurable, ?_⟩
  rw [gaussianVelocityMeasure_eq_stdGaussian]
  exact IsGaussian.map_rotation_eq_self integral_id_stdGaussian θ

/-- The map `(x, y) ↦ cos θ x − sin θ y` pushes `γ ⊗ γ` to `γ`, for every continuous integrand. -/
private theorem integral_comp_cos_sub_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Vec n → E) (hφ : Continuous φ) (θ : ℝ) :
    ∫ p, φ (Real.cos θ • p.1 - Real.sin θ • p.2) ∂(Measure.prod γ γ) = ∫ x, φ x ∂γ := by
  have hrot := measurePreserving_rotation (n := n) (-θ)
  have h : ∀ p : Vec n × Vec n,
      Real.cos θ • p.1 - Real.sin θ • p.2 = (ContinuousLinearMap.rotation (-θ) p).1 := by
    intro p
    simp [ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  have hm := integral_map (μ := Measure.prod γ γ) hrot.measurable.aemeasurable
    (f := fun q : Vec n × Vec n => φ q.1) (hφ.comp continuous_fst).aestronglyMeasurable
  rw [hrot.map_eq] at hm
  simp_rw [h]
  rw [← hm, integral_fun_fst]
  simp

/-- The map `(x, y) ↦ cos θ x − sin θ y` preserves integrability against `γ ⊗ γ` and `γ`. -/
private theorem integrable_comp_cos_sub_sin {φ : Vec n → ℝ} (hφ : Integrable φ γ) (θ : ℝ) :
    Integrable (fun p : Vec n × Vec n => φ (Real.cos θ • p.1 - Real.sin θ • p.2))
      (Measure.prod γ γ) := by
  have hrot := measurePreserving_rotation (n := n) (-θ)
  have h : (fun p : Vec n × Vec n => φ (Real.cos θ • p.1 - Real.sin θ • p.2)) =
      (fun p => φ p.1) ∘ ContinuousLinearMap.rotation (-θ) := by
    funext p
    simp [ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  rw [h]
  exact (hrot.integrable_comp (hφ.comp_fst γ).aestronglyMeasurable).2 (hφ.comp_fst γ)

/-- The inverse rotation: `cos θ Z_θ − sin θ W_θ = x` for `(Z_θ, W_θ)` the rotation of `(x, y)`. -/
private theorem cos_smul_sub_sin_smul_rotation (θ : ℝ) (p : Vec n × Vec n) :
    Real.cos θ • (ContinuousLinearMap.rotation θ p).1 -
      Real.sin θ • (ContinuousLinearMap.rotation θ p).2 = p.1 := by
  simp only [ContinuousLinearMap.rotation_apply]
  linear_combination (norm := module) Real.cos_sq_add_sin_sq θ • p.1

/-! ### Elementary bounds and the Gaussian measure as a density -/

private theorem inner_le_half_add (a b : Vec n) : ⟪a, b⟫ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  nlinarith [real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]

private theorem norm_inner_le_half_add (a b : Vec n) : ‖⟪a, b⟫‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  rw [Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]

private theorem norm_mul_inner_le (a : ℝ) (u v : Vec n) :
    ‖a * ⟪u, v⟫‖ ≤ (a ^ 2 + ‖u‖ ^ 2 * ‖v‖ ^ 2) / 2 := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm u v
  have h2 : |a| * |⟪u, v⟫| ≤ |a| * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  nlinarith [sq_nonneg (|a| - ‖u‖ * ‖v‖), sq_abs a]

/-- Integrability against `γ` is integrability of the `M`-weighted function. -/
private theorem integrable_mul_maxwellian_iff {F : Vec n → ℝ} :
    Integrable F γ ↔ Integrable (fun y => F y * maxwellian y) := by
  rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
    measurable_ofReal_maxwellian (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul, mul_comm]

private theorem integral_eq_integral_mul_maxwellian (F : Vec n → ℝ) :
    ∫ y, F y ∂γ = ∫ y, F y * maxwellian y := by
  rw [integral_gaussianVelocityMeasure]
  simp only [smul_eq_mul, mul_comm]

/-- The second moment `∫ |y|² M dy` is finite. -/
private theorem integrable_norm_sq_gaussianVelocityMeasure :
    Integrable (fun y : Vec n => ‖y‖ ^ 2) γ := by
  rw [gaussianVelocityMeasure_eq_stdGaussian]
  exact (IsGaussian.memLp_two_id (μ := stdGaussian (Vec n))).integrable_norm_pow' (p := 2)

/-! ### The arc, and Gaussian integration by parts in one direction -/

/-- The derivative along the arc `θ ↦ cos θ x + sin θ y`. -/
private theorem hasDerivAt_arc {g : Vec n → ℝ} (hg : Differentiable ℝ g) (x y : Vec n)
    (θ : ℝ) :
    HasDerivAt (fun θ => g (Real.cos θ • x + Real.sin θ • y))
      ⟪∇ g (Real.cos θ • x + Real.sin θ • y), -Real.sin θ • x + Real.cos θ • y⟫ θ := by
  have hc : HasDerivAt (fun θ => Real.cos θ • x + Real.sin θ • y)
      (-Real.sin θ • x + Real.cos θ • y) θ :=
    ((Real.hasDerivAt_cos θ).smul_const x).add ((Real.hasDerivAt_sin θ).smul_const y)
  have h := (hg (Real.cos θ • x + Real.sin θ • y)).hasFDerivAt.comp_hasDerivAt θ hc
  rwa [← inner_gradient_left] at h

/-- `g(y) − g(x) = ∫₀^{π/2} ⟨∇g(Z_θ), W_θ⟩ dθ`, with `(Z_θ, W_θ)` the rotation of `(x, y)`. -/
private theorem sub_eq_integral_arc {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g) (p : Vec n × Vec n) :
    g p.2 - g p.1 = ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ⟪∇ g (ContinuousLinearMap.rotation θ p).1, (ContinuousLinearMap.rotation θ p).2⟫ := by
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  simp only [ContinuousLinearMap.rotation_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_arc hd p.1 p.2 θ)]
  · simp
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((continuous_gradient hg).comp ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const))).inner
      (((Real.continuous_sin.neg).smul continuous_const).add
        (Real.continuous_cos.smul continuous_const))

/-- Directional Gaussian integration by parts: `∫ ⟨v, y⟩ F M dy = ∫ DF(y) v M dy`. -/
private theorem integral_inner_mul_eq_integral_fderiv {F : Vec n → ℝ} (hF : Differentiable ℝ F)
    (v : Vec n)
    (h₁ : Integrable (fun y => fderiv ℝ F y v * maxwellian y))
    (h₂ : Integrable (fun y => ⟪v, y⟫ * F y * maxwellian y))
    (h₃ : Integrable (fun y => F y * maxwellian y)) :
    ∫ y, ⟪v, y⟫ * F y * maxwellian y = ∫ y, fderiv ℝ F y v * maxwellian y := by
  have hM : ∀ y, F y * fderiv ℝ maxwellian y v = -(⟪v, y⟫ * F y * maxwellian y) := fun y => by
    rw [(hasFDerivAt_maxwellian y).fderiv]
    simp [innerSL_apply_apply, real_inner_comm]
    ring
  have h₂' : Integrable fun y => F y * fderiv ℝ maxwellian y v := by
    simp_rw [hM]; exact h₂.neg
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂' h₃
    (fun y _ => hF y) (fun y _ => (hasFDerivAt_maxwellian y).differentiableAt)
  simp only [hM, integral_neg, neg_inj] at h
  exact h

/-! ### The covariance identity -/

/-- `E⟨∇g(cos θ X − sin θ Y), ∇g(X)⟩ ≤ E|∇g|²`, by `⟨a, b⟩ ≤ (|a|² + |b|²)/2` and the invariance
of the marginal. -/
private theorem integral_inner_gradient_comp_cos_sub_sin_le {g : Vec n → ℝ}
    (hg : ContDiff ℝ 1 g) (hDg2 : MemLp (fun y => ‖∇ g y‖) 2 γ) (θ : ℝ) :
    ∫ p, ⟪∇ g (Real.cos θ • p.1 - Real.sin θ • p.2), ∇ g p.1⟫ ∂(Measure.prod γ γ) ≤
      ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
  have hcont := continuous_gradient hg
  have hsq : Integrable (fun y => ‖∇ g y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq (hcont.norm.aestronglyMeasurable)).1 hDg2
  set A : Vec n × Vec n → ℝ := fun p => ‖∇ g (Real.cos θ • p.1 - Real.sin θ • p.2)‖ ^ 2
  set B : Vec n × Vec n → ℝ := fun p => ‖∇ g p.1‖ ^ 2
  set F : Vec n × Vec n → ℝ := fun p => ⟪∇ g (Real.cos θ • p.1 - Real.sin θ • p.2), ∇ g p.1⟫
  have hA : Integrable A (Measure.prod γ γ) := integrable_comp_cos_sub_sin hsq θ
  have hB : Integrable B (Measure.prod γ γ) := hsq.comp_fst γ
  have hAB : Integrable (fun p => (A p + B p) / 2) (Measure.prod γ γ) := (hA.add hB).div_const 2
  have hc1 : Continuous fun p : Vec n × Vec n => Real.cos θ • p.1 - Real.sin θ • p.2 := by
    fun_prop
  have hFc : Continuous F := (hcont.comp hc1).inner (hcont.comp continuous_fst)
  have hI : Integrable F (Measure.prod γ γ) :=
    hAB.mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => norm_inner_le_half_add _ _)
  have h1 : ∫ p, F p ∂(Measure.prod γ γ) ≤ ∫ p, (A p + B p) / 2 ∂(Measure.prod γ γ) :=
    integral_mono hI hAB fun p => inner_le_half_add _ _
  have h2 : ∫ p, (A p + B p) / 2 ∂(Measure.prod γ γ) = ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
    rw [integral_div, integral_add hA hB]
    have hA' : ∫ p, A p ∂(Measure.prod γ γ) = ∫ y, ‖∇ g y‖ ^ 2 ∂γ :=
      integral_comp_cos_sub_sin (fun y => ‖∇ g y‖ ^ 2) (hcont.norm.pow 2) θ
    have hB' : ∫ p, B p ∂(Measure.prod γ γ) = ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
      have := integral_fun_fst (μ := γ) (ν := γ) (fun y => ‖∇ g y‖ ^ 2)
      simpa [B] using this
    rw [hA', hB']
    ring
  exact h1.trans h2.le

/-- After the change of variables, the integrand `g(cos θ x − sin θ y) ⟨∇g(x), y⟩` is
integrable. -/
private theorem integrable_comp_cos_sub_sin_mul_inner {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (hg2 : MemLp g 2 γ) (hDg2 : MemLp (fun y => ‖∇ g y‖) 2 γ) (θ : ℝ) :
    Integrable (fun q : Vec n × Vec n =>
      g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫) (Measure.prod γ γ) := by
  have hgc : Continuous g := hg.continuous
  have hcont := continuous_gradient hg
  have hsq : Integrable (fun y => g y ^ 2) γ := hg2.integrable_sq
  have hDsq : Integrable (fun y => ‖∇ g y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq (hcont.norm.aestronglyMeasurable)).1 hDg2
  set A : Vec n × Vec n → ℝ := fun q => g (Real.cos θ • q.1 - Real.sin θ • q.2) ^ 2
  set B : Vec n × Vec n → ℝ := fun q => ‖∇ g q.1‖ ^ 2 * ‖q.2‖ ^ 2
  have hA : Integrable A (Measure.prod γ γ) := integrable_comp_cos_sub_sin hsq θ
  have hB : Integrable B (Measure.prod γ γ) :=
    hDsq.mul_prod integrable_norm_sq_gaussianVelocityMeasure
  have hAB : Integrable (fun q => (A q + B q) / 2) (Measure.prod γ γ) := (hA.add hB).div_const 2
  have hc1 : Continuous fun p : Vec n × Vec n => Real.cos θ • p.1 - Real.sin θ • p.2 := by
    fun_prop
  have hΦc : Continuous fun q : Vec n × Vec n =>
      g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫ :=
    (hgc.comp hc1).mul ((hcont.comp continuous_fst).inner continuous_snd)
  exact hAB.mono' hΦc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => norm_mul_inner_le _ _ _)

/-- The integrand `g(x) ⟨∇g(Z_θ), W_θ⟩` is the rotation of `g(cos θ x − sin θ y) ⟨∇g(x), y⟩`. -/
private theorem mul_inner_rotation_eq_comp {g : Vec n → ℝ} (θ : ℝ) :
    (fun p : Vec n × Vec n => g p.1 *
      ⟪∇ g (ContinuousLinearMap.rotation θ p).1, (ContinuousLinearMap.rotation θ p).2⟫) =
      (fun q : Vec n × Vec n => g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫) ∘
        ContinuousLinearMap.rotation θ := by
  funext p
  simp only [Function.comp_apply, cos_smul_sub_sin_smul_rotation]

/-- The integrand `g(x) ⟨∇g(Z_θ), W_θ⟩` is integrable. -/
private theorem integrable_mul_inner_rotation {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (hg2 : MemLp g 2 γ) (hDg2 : MemLp (fun y => ‖∇ g y‖) 2 γ) (θ : ℝ) :
    Integrable (fun p : Vec n × Vec n => g p.1 *
        ⟪∇ g (ContinuousLinearMap.rotation θ p).1, (ContinuousLinearMap.rotation θ p).2⟫)
      (Measure.prod γ γ) := by
  have hΦ := integrable_comp_cos_sub_sin_mul_inner hg hg2 hDg2 θ
  rw [mul_inner_rotation_eq_comp]
  exact ((measurePreserving_rotation θ).integrable_comp hΦ.aestronglyMeasurable).2 hΦ

/-- The integral of `g(x) ⟨∇g(Z_θ), W_θ⟩` is that of `g(cos θ x − sin θ y) ⟨∇g(x), y⟩`. -/
private theorem integral_mul_inner_rotation {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g) (θ : ℝ) :
    ∫ p, g p.1 * ⟪∇ g (ContinuousLinearMap.rotation θ p).1,
        (ContinuousLinearMap.rotation θ p).2⟫ ∂(Measure.prod γ γ) =
      ∫ q, g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫ ∂(Measure.prod γ γ) := by
  have hrot := measurePreserving_rotation (n := n) θ
  have hc1 : Continuous fun p : Vec n × Vec n => Real.cos θ • p.1 - Real.sin θ • p.2 := by
    fun_prop
  have hΦc : Continuous fun q : Vec n × Vec n =>
      g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫ :=
    (hg.continuous.comp hc1).mul (((continuous_gradient hg).comp continuous_fst).inner
      continuous_snd)
  rw [mul_inner_rotation_eq_comp]
  have hm := integral_map (μ := Measure.prod γ γ) hrot.measurable.aemeasurable
    hΦc.aestronglyMeasurable
  rw [hrot.map_eq] at hm
  exact hm.symm

/-- The Gaussian integration by parts in `y`, for almost every `x`:
`E g(cos θ X − sin θ Y) ⟨∇g(X), Y⟩ = −sin θ E⟨∇g(cos θ X − sin θ Y), ∇g(X)⟩`. -/
private theorem integral_comp_cos_sub_sin_mul_inner_eq {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (hg2 : MemLp g 2 γ) (hDg2 : MemLp (fun y => ‖∇ g y‖) 2 γ) (θ : ℝ) :
    ∫ q, g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫ ∂(Measure.prod γ γ) =
      -Real.sin θ * ∫ q, ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫
        ∂(Measure.prod γ γ) := by
  have hcont := continuous_gradient hg
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hΦ := integrable_comp_cos_sub_sin_mul_inner hg hg2 hDg2 θ
  have hc1 : Continuous fun p : Vec n × Vec n => Real.cos θ • p.1 - Real.sin θ • p.2 := by
    fun_prop
  have hDsq : Integrable (fun y => ‖∇ g y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq (hcont.norm.aestronglyMeasurable)).1 hDg2
  set A : Vec n × Vec n → ℝ := fun q => ‖∇ g (Real.cos θ • q.1 - Real.sin θ • q.2)‖ ^ 2
  set B : Vec n × Vec n → ℝ := fun q => ‖∇ g q.1‖ ^ 2
  have hA : Integrable A (Measure.prod γ γ) := integrable_comp_cos_sub_sin hDsq θ
  have hB : Integrable B (Measure.prod γ γ) := hDsq.comp_fst γ
  have hAB : Integrable (fun q => (A q + B q) / 2) (Measure.prod γ γ) := (hA.add hB).div_const 2
  have hGc : Continuous fun q : Vec n × Vec n =>
      ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫ :=
    (hcont.comp hc1).inner (hcont.comp continuous_fst)
  have hG : Integrable (fun q : Vec n × Vec n =>
      ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫) (Measure.prod γ γ) :=
    hAB.mono' hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => norm_inner_le_half_add _ _)
  have hH : Integrable (fun q : Vec n × Vec n => g (Real.cos θ • q.1 - Real.sin θ • q.2))
      (Measure.prod γ γ) :=
    integrable_comp_cos_sub_sin (hg2.integrable one_le_two) θ
  rw [integral_prod _ hΦ, integral_prod _ hG, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hΦ.prod_right_ae, hG.prod_right_ae, hH.prod_right_ae] with x hΦx hGx hHx
  set F : Vec n → ℝ := fun y => g (Real.cos θ • x - Real.sin θ • y) with hFdef
  set v : Vec n := ∇ g x with hvdef
  have hl : ∀ y : Vec n, HasFDerivAt (fun y : Vec n => Real.cos θ • x - Real.sin θ • y)
      (-(Real.sin θ • ContinuousLinearMap.id ℝ (Vec n))) y := fun y =>
    ((hasFDerivAt_id y).const_smul (Real.sin θ)).const_sub (Real.cos θ • x)
  have hFd : ∀ y, HasFDerivAt F ((fderiv ℝ g (Real.cos θ • x - Real.sin θ • y)).comp
      (-(Real.sin θ • ContinuousLinearMap.id ℝ (Vec n)))) y := fun y =>
    (hd _).hasFDerivAt.comp y (hl y)
  have hFv : ∀ y, fderiv ℝ F y v =
      -Real.sin θ * ⟪∇ g (Real.cos θ • x - Real.sin θ • y), ∇ g x⟫ := by
    intro y
    rw [(hFd y).fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_neg, map_smul, smul_eq_mul, hvdef, inner_gradient_left]
    ring
  have hFdiff : Differentiable ℝ F := fun y => (hFd y).differentiableAt
  have h₁ : Integrable (fun y => fderiv ℝ F y v * maxwellian y) := by
    have h0 := (integrable_mul_maxwellian_iff.1 hGx).const_mul (-Real.sin θ)
    refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hFv]
    ring
  have h₂ : Integrable (fun y => ⟪v, y⟫ * F y * maxwellian y) := by
    refine (integrable_mul_maxwellian_iff.1 hΦx).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hFdef, hvdef]
    ring
  have h₃ : Integrable (fun y => F y * maxwellian y) := integrable_mul_maxwellian_iff.1 hHx
  have hibp := integral_inner_mul_eq_integral_fderiv hFdiff v h₁ h₂ h₃
  rw [integral_eq_integral_mul_maxwellian, integral_eq_integral_mul_maxwellian,
    ← integral_const_mul]
  calc ∫ y, g (Real.cos θ • x - Real.sin θ • y) * ⟪∇ g x, y⟫ * maxwellian y
      = ∫ y, ⟪v, y⟫ * F y * maxwellian y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hFdef, hvdef]
        ring
    _ = ∫ y, fderiv ℝ F y v * maxwellian y := hibp
    _ = ∫ y, -Real.sin θ * (⟪∇ g (Real.cos θ • x - Real.sin θ • y), ∇ g x⟫ * maxwellian y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hFv]
        ring

/-- The covariance identity
`Var g = ∫₀^{π/2} sin θ E⟨∇g(cos θ X − sin θ Y), ∇g(X)⟩ dθ`. -/
private theorem integral_sq_sub_sq_integral_eq {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (hg2 : MemLp g 2 γ) (hDg2 : MemLp (fun y => ‖∇ g y‖) 2 γ) :
    ∫ y, g y ^ 2 ∂γ - (∫ y, g y ∂γ) ^ 2 =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ *
        ∫ q, ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫ ∂(Measure.prod γ γ) := by
  have hgc : Continuous g := hg.continuous
  have hcont := continuous_gradient hg
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hg1 : Integrable g γ := hg2.integrable one_le_two
  have hsq : Integrable (fun y => g y ^ 2) γ := hg2.integrable_sq
  have hDsq : Integrable (fun y => ‖∇ g y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq (hcont.norm.aestronglyMeasurable)).1 hDg2
  set K : Vec n × Vec n → ℝ → ℝ := fun p θ => g p.1 *
    ⟪∇ g (ContinuousLinearMap.rotation θ p).1, (ContinuousLinearMap.rotation θ p).2⟫ with hKdef
  have hr : Continuous fun z : (Vec n × Vec n) × ℝ => ContinuousLinearMap.rotation z.2 z.1 := by
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop
  have hKc : Continuous (Function.uncurry K) :=
    (hgc.comp (continuous_fst.comp continuous_fst)).mul
      ((hcont.comp (continuous_fst.comp hr)).inner (continuous_snd.comp hr))
  set C : ℝ := (∫ y, g y ^ 2 ∂γ + (∫ y, ‖∇ g y‖ ^ 2 ∂γ) * ∫ y, ‖y‖ ^ 2 ∂γ) / 2
  have hbound : ∀ θ, ∫ p, ‖K p θ‖ ∂(Measure.prod γ γ) ≤ C := by
    intro θ
    have hrot := measurePreserving_rotation (n := n) θ
    have hΦ := integrable_comp_cos_sub_sin_mul_inner hg hg2 hDg2 θ
    set N : Vec n × Vec n → ℝ := fun q =>
      ‖g (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪∇ g q.1, q.2⟫‖ with hNdef
    have hc1 : Continuous fun p : Vec n × Vec n => Real.cos θ • p.1 - Real.sin θ • p.2 := by
      fun_prop
    have hNc : Continuous N :=
      ((hgc.comp hc1).mul ((hcont.comp continuous_fst).inner continuous_snd)).norm
    have hKΦ : (fun p => ‖K p θ‖) = N ∘ ContinuousLinearMap.rotation θ := by
      funext p
      simp only [hKdef, hNdef, Function.comp_apply, cos_smul_sub_sin_smul_rotation]
    have hm : ∫ q, N q ∂(Measure.map (ContinuousLinearMap.rotation θ) (Measure.prod γ γ)) =
        ∫ p, N (ContinuousLinearMap.rotation θ p) ∂(Measure.prod γ γ) :=
      integral_map hrot.measurable.aemeasurable hNc.aestronglyMeasurable
    rw [hrot.map_eq] at hm
    have hKΦ' : ∫ p, ‖K p θ‖ ∂(Measure.prod γ γ) = ∫ q, N q ∂(Measure.prod γ γ) := by
      rw [hm, hKΦ]; rfl
    rw [hKΦ']
    set A : Vec n × Vec n → ℝ := fun q => g (Real.cos θ • q.1 - Real.sin θ • q.2) ^ 2
    set B : Vec n × Vec n → ℝ := fun q => ‖∇ g q.1‖ ^ 2 * ‖q.2‖ ^ 2
    have hA : Integrable A (Measure.prod γ γ) := integrable_comp_cos_sub_sin hsq θ
    have hB : Integrable B (Measure.prod γ γ) :=
      hDsq.mul_prod integrable_norm_sq_gaussianVelocityMeasure
    have hAB : Integrable (fun q => (A q + B q) / 2) (Measure.prod γ γ) := (hA.add hB).div_const 2
    calc ∫ q, N q ∂(Measure.prod γ γ) ≤ ∫ q, (A q + B q) / 2 ∂(Measure.prod γ γ) :=
          integral_mono hΦ.norm hAB fun q => norm_mul_inner_le _ _ _
      _ = C := by
          have hA' : ∫ q, A q ∂(Measure.prod γ γ) = ∫ y, g y ^ 2 ∂γ :=
            integral_comp_cos_sub_sin (fun y => g y ^ 2) (hgc.pow 2) θ
          have hB' : ∫ q, B q ∂(Measure.prod γ γ) = (∫ y, ‖∇ g y‖ ^ 2 ∂γ) * ∫ y, ‖y‖ ^ 2 ∂γ :=
            integral_prod_mul (fun y => ‖∇ g y‖ ^ 2) (fun y : Vec n => ‖y‖ ^ 2)
          rw [integral_div, integral_add hA hB, hA', hB']
  have hint : Integrable (Function.uncurry K)
      ((Measure.prod γ γ).prod (volume.restrict (Set.Ioc 0 (Real.pi / 2)))) := by
    rw [integrable_prod_iff' hKc.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun θ => integrable_mul_inner_rotation hg hg2 hDg2 θ,
      ?_⟩
    have hsm : StronglyMeasurable fun θ : ℝ => ∫ p, ‖K p θ‖ ∂(Measure.prod γ γ) :=
      StronglyMeasurable.integral_prod_right (f := fun θ p => ‖K p θ‖)
        ((hKc.norm.comp continuous_swap).stronglyMeasurable)
    refine Integrable.of_bound hsm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbound θ
  have hpt : ∀ p : Vec n × Vec n, g p.1 * (g p.2 - g p.1) =
      ∫ θ in Set.Ioc 0 (Real.pi / 2), K p θ := by
    intro p
    rw [sub_eq_integral_arc hg p, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hpi]
  have hswap := integral_integral_swap hint
  have hL : ∫ p, g p.1 * (g p.2 - g p.1) ∂(Measure.prod γ γ) =
      (∫ y, g y ∂γ) ^ 2 - ∫ y, g y ^ 2 ∂γ := by
    have h1 : Integrable (fun p : Vec n × Vec n => g p.1 * g p.2) (Measure.prod γ γ) :=
      hg1.mul_prod hg1
    have h2 : Integrable (fun p : Vec n × Vec n => g p.1 * g p.1) (Measure.prod γ γ) := by
      simpa [pow_two] using hsq.comp_fst γ
    have h3 : ∫ p, g p.1 * g p.1 ∂(Measure.prod γ γ) = ∫ y, g y ^ 2 ∂γ := by
      have := integral_fun_fst (μ := γ) (ν := γ) (fun y => g y ^ 2)
      simpa [pow_two] using this
    simp_rw [mul_sub]
    rw [integral_sub h1 h2, integral_prod_mul, h3, pow_two]
  have hR : ∀ θ, ∫ p, K p θ ∂(Measure.prod γ γ) = -Real.sin θ *
      ∫ q, ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫ ∂(Measure.prod γ γ) := by
    intro θ
    rw [integral_mul_inner_rotation hg θ, integral_comp_cos_sub_sin_mul_inner_eq hg hg2 hDg2 θ]
  have key : (∫ y, g y ∂γ) ^ 2 - ∫ y, g y ^ 2 ∂γ =
      ∫ θ in Set.Ioc 0 (Real.pi / 2), -Real.sin θ *
        ∫ q, ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫ ∂(Measure.prod γ γ) := by
    rw [← hL]
    simp_rw [hpt]
    rw [hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => hR θ)
  rw [intervalIntegral.integral_of_le hpi]
  simp_rw [neg_mul] at key
  rw [integral_neg] at key
  linarith

/-- The variance form, with the gradient hypothesis on `|∇g|`. -/
private theorem integral_sq_sub_sq_integral_le_of_memLp_norm {g : Vec n → ℝ}
    (hg : ContDiff ℝ 1 g) (hg2 : MemLp g 2 γ) (hDg2 : MemLp (fun y => ‖∇ g y‖) 2 γ) :
    ∫ y, g y ^ 2 ∂γ - (∫ y, g y ∂γ) ^ 2 ≤ ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [integral_sq_sub_sq_integral_eq hg hg2 hDg2]
  set J : ℝ → ℝ := fun θ =>
    ∫ q, ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫ ∂(Measure.prod γ γ) with hJdef
  have hcont := continuous_gradient hg
  have hJm : StronglyMeasurable J := by
    have hc : Continuous fun z : ℝ × (Vec n × Vec n) =>
        ⟪∇ g (Real.cos z.1 • z.2.1 - Real.sin z.1 • z.2.2), ∇ g z.2.1⟫ := by
      have h1 : Continuous fun z : ℝ × (Vec n × Vec n) =>
          Real.cos z.1 • z.2.1 - Real.sin z.1 • z.2.2 := by fun_prop
      exact (hcont.comp h1).inner (hcont.comp (continuous_fst.comp continuous_snd))
    exact StronglyMeasurable.integral_prod_right
      (f := fun θ (q : Vec n × Vec n) => ⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫)
      hc.stronglyMeasurable
  have hJb : ∀ θ, ‖J θ‖ ≤ ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
    intro θ
    have hDsq : Integrable (fun y => ‖∇ g y‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq (hcont.norm.aestronglyMeasurable)).1 hDg2
    set A : Vec n × Vec n → ℝ := fun q => ‖∇ g (Real.cos θ • q.1 - Real.sin θ • q.2)‖ ^ 2
    set B : Vec n × Vec n → ℝ := fun q => ‖∇ g q.1‖ ^ 2
    have hA : Integrable A (Measure.prod γ γ) := integrable_comp_cos_sub_sin hDsq θ
    have hB : Integrable B (Measure.prod γ γ) := hDsq.comp_fst γ
    have hAB : Integrable (fun q => (A q + B q) / 2) (Measure.prod γ γ) := (hA.add hB).div_const 2
    calc ‖J θ‖ ≤ ∫ q, ‖⟪∇ g (Real.cos θ • q.1 - Real.sin θ • q.2), ∇ g q.1⟫‖ ∂(Measure.prod γ γ) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q, (A q + B q) / 2 ∂(Measure.prod γ γ) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hAB (Filter.Eventually.of_forall fun q => norm_inner_le_half_add _ _)
      _ = ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
          have hA' : ∫ q, A q ∂(Measure.prod γ γ) = ∫ y, ‖∇ g y‖ ^ 2 ∂γ :=
            integral_comp_cos_sub_sin (fun y => ‖∇ g y‖ ^ 2) (hcont.norm.pow 2) θ
          have hB' : ∫ q, B q ∂(Measure.prod γ γ) = ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
            have := integral_fun_fst (μ := γ) (ν := γ) (fun y => ‖∇ g y‖ ^ 2)
            simpa [B] using this
          rw [integral_div, integral_add hA hB, hA', hB']
          ring
  have hii : IntervalIntegrable (fun θ => Real.sin θ * J θ) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    refine Integrable.of_bound
      ((Real.continuous_sin.stronglyMeasurable.mul hJm).aestronglyMeasurable)
      (∫ y, ‖∇ g y‖ ^ 2 ∂γ) (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul]
    calc ‖Real.sin θ‖ * ‖J θ‖ ≤ 1 * ∫ y, ‖∇ g y‖ ^ 2 ∂γ :=
          mul_le_mul (by simpa using Real.abs_sin_le_one θ) (hJb θ) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * J θ
      ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
        refine intervalIntegral.integral_mono_on hpi hii
          ((Real.continuous_sin.mul continuous_const).intervalIntegrable _ _) fun θ hθ => ?_
        have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
          (by linarith [hθ.2, Real.pi_pos])
        exact mul_le_mul_of_nonneg_left
          (integral_inner_gradient_comp_cos_sub_sin_le hg hDg2 θ) hs
    _ = ∫ y, ‖∇ g y‖ ^ 2 ∂γ := by
        rw [intervalIntegral.integral_mul_const, integral_sin]
        simp

/-! ### The Gaussian Poincaré inequality -/

/-- **The Gaussian Poincaré inequality, variance form** (graph node
`ext:BGL2014#gaussian-poincare`, `main-ndim-projection.tex` l.2205–2212): for `g ∈ C¹(ℝⁿ)` with
`g, ∇g ∈ L²(M dy)`, `∫ g² M dy − (∫ g M dy)² ≤ ∫ |∇g|² M dy`. The constant is `1`. -/
theorem integral_sq_sub_sq_integral_le {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (hg2 : MemLp g 2 gaussianVelocityMeasure) (hDg2 : MemLp (∇ g) 2 gaussianVelocityMeasure) :
    ∫ y, g y ^ 2 ∂gaussianVelocityMeasure - (∫ y, g y ∂gaussianVelocityMeasure) ^ 2 ≤
      ∫ y, ‖∇ g y‖ ^ 2 ∂gaussianVelocityMeasure :=
  integral_sq_sub_sq_integral_le_of_memLp_norm hg hg2
    ((memLp_norm_iff (continuous_gradient hg).aestronglyMeasurable).2 hDg2)

/-- **The Gaussian Poincaré inequality** (graph node `ext:BGL2014#gaussian-poincare`,
`main-ndim-projection.tex` l.2205–2212): for `g ∈ C¹(ℝⁿ)` with `g, ∇g ∈ L²(M dy)` and
`∫ g M dy = 0`, `∫ g² M dy ≤ ∫ |∇g|² M dy`. The constant is `1`. -/
theorem gaussian_poincare {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (hg2 : MemLp g 2 gaussianVelocityMeasure) (hDg2 : MemLp (∇ g) 2 gaussianVelocityMeasure)
    (hmean : ∫ y, g y ∂gaussianVelocityMeasure = 0) :
    ∫ y, g y ^ 2 ∂gaussianVelocityMeasure ≤ ∫ y, ‖∇ g y‖ ^ 2 ∂gaussianVelocityMeasure := by
  have h := integral_sq_sub_sq_integral_le hg hg2 hDg2
  rwa [hmean, sq, mul_zero, sub_zero] at h

end StationaryKFP
