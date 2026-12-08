/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
public import StationaryKFP.Torus.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import StationaryKFP.Gaussian.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Gaussian measure in the velocity variable

The standard Gaussian measure `M(y) dy` on `ℝⁿ` (`gaussianVelocityMeasure`) is a probability
measure, since `∫ M dy = 1`. The measure `M(y) dx dy` of `𝓗 = L²(𝕋ⁿ × ℝⁿ; M dx dy)`
(`gaussianPhaseMeasure`) is the product of `dx` on the cell and `M(y) dy`, and the Maxwellian
projection `Π f(x) = ∫ f(x, y) M(y) dy` of `sec:approximation#projection` is the integral of
`f(x, ·)` against `M(y) dy` (`main-ndim-projection.tex`, commit `1f1676f`, l.644–647 and
l.1082–1094). With these identities Fubini's theorem applies to integrals over `𝓗`.

Most of these facts also exist as private helpers: the measure, its probability instance, the
product form of `gaussianPhaseMeasure` and the formula for `Π` in
`StationaryKFP.Approximation.Projection`, and the product form of `phaseVolume` in
`StationaryKFP.Approximation.CorrectorNorm`. The change of measure for vector-valued integrands,
`integral_gaussianVelocityMeasure`, is new. This module makes them public. It is shared
infrastructure, not a graph node.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The standard Gaussian measure `M(y) dy` on `ℝⁿ`. -/
def gaussianVelocityMeasure : Measure (Vec n) :=
  volume.withDensity fun y => ENNReal.ofReal (maxwellian y)

/-- The density `M(y)` of `gaussianVelocityMeasure`, as an extended nonnegative real, is
measurable. -/
theorem measurable_ofReal_maxwellian :
    Measurable fun y : Vec n => ENNReal.ofReal (maxwellian y) :=
  ENNReal.measurable_ofReal.comp contDiff_maxwellian.continuous.measurable

/-- `M(y) dy` is a probability measure, since `∫ M dy = 1`. -/
instance isProbabilityMeasure_gaussianVelocityMeasure :
    IsProbabilityMeasure (gaussianVelocityMeasure : Measure (Vec n)) := by
  constructor
  have hM : Integrable (maxwellian : Vec n → ℝ) := by
    simpa using integrable_one_add_norm_pow_mul_maxwellian (n := n) 0
  rw [gaussianVelocityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ fun y => (maxwellian_pos y).le),
    integral_maxwellian, ENNReal.ofReal_one]

/-- Lebesgue measure `dx dv` on `𝕋ⁿ × ℝⁿ` is the product of `dx` on the cell and `dv` on `ℝⁿ`. -/
theorem phaseVolume_eq_torusVolume_prod :
    (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
  rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- `M(y) dx dy` is the product of `dx` on the cell and `M(y) dy`. -/
theorem gaussianPhaseMeasure_eq_torusVolume_prod :
    (gaussianPhaseMeasure : Measure (Vec n × Vec n)) =
      torusVolume.prod gaussianVelocityMeasure := by
  rw [gaussianVelocityMeasure, prod_withDensity_right measurable_ofReal_maxwellian,
    gaussianPhaseMeasure, phaseVolume_eq_torusVolume_prod]

/-- Integration against `M(y) dy` is integration of `M(y) g(y)` against `dy`. -/
theorem integral_gaussianVelocityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Vec n → E) : ∫ y, g y ∂gaussianVelocityMeasure = ∫ y, maxwellian y • g y := by
  rw [gaussianVelocityMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_ofReal_maxwellian (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le]

/-- `Π f(x)` is the integral of `f(x, ·)` against `M(y) dy`. -/
theorem maxwellianProjection_eq_integral_gaussianVelocityMeasure (f : Vec n × Vec n → ℝ)
    (x : Vec n) : maxwellianProjection f x = ∫ y, f (x, y) ∂gaussianVelocityMeasure := by
  rw [integral_gaussianVelocityMeasure, maxwellianProjection]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, mul_comm]

end StationaryKFP
