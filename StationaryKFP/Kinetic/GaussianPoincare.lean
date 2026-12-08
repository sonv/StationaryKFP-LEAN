/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Gaussian.Poincare
import StationaryKFP.Kinetic.ProjectionRegularity

/-!
# The Gaussian Poincaré inequality on `𝓗`

The display `eq:gaussian-poincare` of `main-ndim-projection.tex` (commit `1f1676f`, l.2205–2212):
`‖f‖_𝓗 ≤ ‖∇_y f‖_𝓗` whenever `Π f = 0`, where `𝓗 = L²(𝕋ⁿ × ℝⁿ; M(y) dx dy)` and
`Π f(x) = ∫ f(x, y) M(y) dy` (l.1082–1094). This is graph node `eq:gaussian-poincare`. The source
names no function class; it applies the display to `r` and `∂_{x_k} r`, which lie in the class
`𝒮_M` of `def:SM` (l.1592–1597), so the display is stated here for `f ∈ 𝒮_M`.

The proof is the sentence of l.2212: the display "follows from the corresponding inequality for
`M(y) dy` at each fixed `x`". The measure `M(y) dx dy` is the product of `dx` on the cell and
`M(y) dy`, so by Fubini's theorem it suffices to apply the Gaussian Poincaré inequality of graph
node `ext:BGL2014#gaussian-poincare` (`integral_sq_sub_sq_integral_le`, variance form) to the fiber
`g = f(x, ·)` for almost every `x`. The variance of the fiber is `∫ (f(x, y) − Π f(x))² M dy`, so
this gives `‖(I − Π) f‖²_𝓗 ≤ ‖∇_y f‖²_𝓗` for every `f ∈ 𝒮_M`, and the display follows when
`Π f = 0` almost everywhere.
-/

public section

open MeasureTheory
open scoped Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- `|∇_y f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun y => f (p.1, y)) p.2‖ ≤ ‖fderiv ℝ f p‖ := by
  have hfib : HasFDerivAt (fun y' => f (p.1, y'))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) p.2 :=
    (hf p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [gradient, LinearIsometryEquiv.norm_map, hfib.fderiv]
  calc ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖
      ≤ ‖fderiv ℝ f p‖ * ‖ContinuousLinearMap.inr ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f p‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inr_le_one ℝ (Vec n) (Vec n)
    _ = ‖fderiv ℝ f p‖ := mul_one _

/-- The velocity gradient `∇_y f` of a `C¹` function is continuous on the phase space. -/
private theorem continuous_gradient_fiber {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun y => f (p.1, y)) p.2 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have h : ∀ p : Vec n × Vec n, fderiv ℝ (fun y => f (p.1, y)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) := fun p =>
    ((hd p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  simp only [gradient, h]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- **`eq:gaussian-poincare`, variance form on `𝓗`** (graph node `eq:gaussian-poincare`,
`main-ndim-projection.tex` l.2205–2212, with `𝓗` and `Π` from l.1082–1094 and `𝒮_M` from
`def:SM`, l.1592–1597): `‖(I − Π) f‖²_𝓗 ≤ ‖∇_y f‖²_𝓗` for `f ∈ 𝒮_M`. The constant is `1`. -/
theorem integral_sub_maxwellianProjection_sq_le {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    ∫ p, (f p - maxwellianProjection f p.1) ^ 2 ∂gaussianPhaseMeasure ≤
      ∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure := by
  have hr : MemSM (fun p => f p - maxwellianProjection f p.1) := hf.sub_maxwellianProjection_fst
  obtain ⟨hs, -, hL⟩ := hf
  have hf1 : ContDiff ℝ 1 f := hs.of_le (by simp)
  have hd : Differentiable ℝ f := hs.differentiable (by simp)
  have cG := continuous_gradient_fiber hf1
  have h0 : MemLp (fun p => ‖f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 0
  have h1 : MemLp (fun p => ‖fderiv ℝ f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 1
  have iF : Integrable (fun p => f p ^ 2) gaussianPhaseMeasure := by
    simpa [sq_abs] using h0.integrable_sq
  have iG : Integrable (fun p => ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2) gaussianPhaseMeasure := by
    refine h1.integrable_sq.mono' (cG.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_fiber_le hd p) 2
  have hr0 : MemLp (fun p => ‖f p - maxwellianProjection f p.1‖) 2 gaussianPhaseMeasure := by
    simpa using hr.2.2 0 0
  have iR : Integrable (fun p => (f p - maxwellianProjection f p.1) ^ 2)
      gaussianPhaseMeasure := by
    simpa [sq_abs] using hr0.integrable_sq
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at iF iG iR ⊢
  rw [integral_prod _ iR, integral_prod _ iG]
  refine integral_mono_ae iR.integral_prod_left iG.integral_prod_left ?_
  filter_upwards [iF.prod_right_ae, iG.prod_right_ae] with x hFx hGx
  have hgx : ContDiff ℝ 1 (fun y => f (x, y)) := hf1.comp (contDiff_const.prodMk contDiff_id)
  have hg2 : MemLp (fun y => f (x, y)) 2 gaussianVelocityMeasure :=
    (memLp_two_iff_integrable_sq hgx.continuous.aestronglyMeasurable).2 hFx
  have hDg2 : MemLp (∇ (fun y' => f (x, y'))) 2 gaussianVelocityMeasure :=
    (memLp_two_iff_integrable_sq_norm (continuous_gradient hgx).aestronglyMeasurable).2 hGx
  have hP := integral_sq_sub_sq_integral_le hgx hg2 hDg2
  have hg1 : Integrable (fun y => f (x, y)) gaussianVelocityMeasure := hg2.integrable one_le_two
  have hexp : ∫ y, (f (x, y) - maxwellianProjection f x) ^ 2 ∂gaussianVelocityMeasure =
      ∫ y, f (x, y) ^ 2 ∂gaussianVelocityMeasure -
        (∫ y, f (x, y) ∂gaussianVelocityMeasure) ^ 2 := by
    rw [maxwellianProjection_eq_integral_gaussianVelocityMeasure f x]
    set c := ∫ y, f (x, y) ∂gaussianVelocityMeasure
    have hsplit : ∀ y, (f (x, y) - c) ^ 2 = (f (x, y) ^ 2 - 2 * c * f (x, y)) + c ^ 2 :=
      fun y => by ring
    simp_rw [hsplit]
    have i2 : Integrable (fun y => 2 * c * f (x, y)) gaussianVelocityMeasure :=
      hg1.const_mul (2 * c)
    have i1 : Integrable (fun y => f (x, y) ^ 2 - 2 * c * f (x, y)) gaussianVelocityMeasure :=
      hFx.sub i2
    rw [integral_add i1 (integrable_const (c ^ 2)), integral_sub hFx i2, integral_const_mul,
      integral_const]
    simp only [probReal_univ, one_smul, c]
    ring
  simpa [hexp] using hP

/-- **`eq:gaussian-poincare`, squared** (graph node `eq:gaussian-poincare`,
`main-ndim-projection.tex` l.2205–2212, with `𝓗` and `Π` from l.1082–1094 and `𝒮_M` from
`def:SM`, l.1592–1597): `‖f‖²_𝓗 ≤ ‖∇_y f‖²_𝓗` for `f ∈ 𝒮_M` with `Π f = 0` almost
everywhere on `𝕋ⁿ`. -/
theorem integral_sq_le_integral_norm_gradient_sq {f : Vec n × Vec n → ℝ} (hf : MemSM f)
    (hPi : ∀ᵐ x ∂torusVolume, maxwellianProjection f x = 0) :
    ∫ p, f p ^ 2 ∂gaussianPhaseMeasure ≤
      ∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure := by
  have h := integral_sub_maxwellianProjection_sq_le hf
  have hae : ∀ᵐ p ∂(gaussianPhaseMeasure : Measure (Vec n × Vec n)),
      (f p - maxwellianProjection f p.1) ^ 2 = f p ^ 2 := by
    rw [gaussianPhaseMeasure_eq_torusVolume_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPi] with p hp
    rw [hp, sub_zero]
  rwa [integral_congr_ae hae] at h

/-- **`eq:gaussian-poincare`** (graph node `eq:gaussian-poincare`, `main-ndim-projection.tex`
l.2205–2212, with `𝓗` and `Π` from l.1082–1094 and `𝒮_M` from `def:SM`, l.1592–1597):
`‖f‖_𝓗 ≤ ‖∇_y f‖_𝓗` for `f ∈ 𝒮_M` with `Π f = 0` almost everywhere on `𝕋ⁿ`. The constant
is `1`. -/
theorem sqrt_integral_sq_le_sqrt_integral_norm_gradient_sq {f : Vec n × Vec n → ℝ}
    (hf : MemSM f) (hPi : ∀ᵐ x ∂torusVolume, maxwellianProjection f x = 0) :
    Real.sqrt (∫ p, f p ^ 2 ∂gaussianPhaseMeasure) ≤
      Real.sqrt (∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure) :=
  Real.sqrt_le_sqrt (integral_sq_le_integral_norm_gradient_sq hf hPi)

end StationaryKFP
