/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Gaussian.PhaseMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The velocity Gaussian is Mathlib's standard Gaussian

The measure `M(y) dy` on `ℝⁿ` (`gaussianVelocityMeasure`, the velocity factor of the measure
`M(y) dx dy` of `𝓗 = L²(𝕋ⁿ × ℝⁿ; M(y) dx dy)` in `main-ndim-projection.tex`, commit `1f1676f`,
l.1091) has characteristic function `e^{−|t|²/2}`, so it is `stdGaussian (Vec n)`. This opens
Mathlib's Gaussian API, for example rotation invariance
(`IsGaussian.map_rotation_eq_self`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

private theorem const_mul_cpow (n : ℕ) :
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 / 2)) ^ ((n : ℂ) / 2) = 1 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ((Real.pi : ℂ) / (1 / 2)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_mul, neg_div,
    Real.rpow_neg hpos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', Complex.ofReal_one]

/-- The characteristic function of `M(y) dy` is `e^{−|t|²/2}`. -/
theorem charFun_gaussianVelocityMeasure (t : Vec n) :
    charFun (gaussianVelocityMeasure : Measure (Vec n)) t =
      Complex.exp (-(‖t‖ : ℂ) ^ 2 / 2) := by
  rw [charFun_apply, integral_gaussianVelocityMeasure]
  have hpt : ∀ y : Vec n, maxwellian y • Complex.exp (↑(⟪y, t⟫) * Complex.I) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * ↑‖y‖ ^ 2 + Complex.I * ↑(⟪t, y⟫)) := by
    intro y
    rw [Complex.real_smul, maxwellian, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num),
    finrank_euclideanSpace_fin, ← mul_assoc, const_mul_cpow, one_mul]
  congr 1
  rw [Complex.I_sq]
  ring

/-- **The Gaussian bridge.** `M(y) dy` is the standard Gaussian measure on `ℝⁿ`. -/
theorem gaussianVelocityMeasure_eq_stdGaussian :
    (gaussianVelocityMeasure : Measure (Vec n)) = stdGaussian (Vec n) :=
  Measure.ext_of_charFun (funext fun t => by
    rw [charFun_gaussianVelocityMeasure, charFun_stdGaussian])

end StationaryKFP
