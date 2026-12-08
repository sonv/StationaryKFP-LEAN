/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Gaussian.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# The Maxwellian projection is the orthogonal projection onto functions of `x`

Graph node `sec:approximation#Pi-orthogonal` of `main-ndim-projection.tex` (commit `1f1676f`,
l.1106–1111). The Maxwellian projection `Π f(x) = ∫ f(x, y) M(y) dy` (`maxwellianProjection`,
graph node `sec:approximation#projection`, l.1082–1094), regarded also as a function of `(x, y)`
independent of `y` (l.1088), acts on `𝓗 = L²(𝕋ⁿ × ℝⁿ; M(y) dx dy)` (`gaussianPhaseMeasure`,
l.1089–1094):

- `Π` is idempotent and self-adjoint on `𝓗`, since `∫ M dy = 1` (l.1106–1107):
  `maxwellianProjection_fun_fst` (`Π a = a` for a function `a` of `x` alone),
  `maxwellianProjection_maxwellianProjection` (`Π Π f = Π f`), `memLp_maxwellianProjection`
  (`Π` maps `𝓗` to `𝓗`) and `integral_maxwellianProjection_mul` (`⟨Π f, g⟩_𝓗 = ⟨f, Π g⟩_𝓗`);
- `Π` is the orthogonal projection onto the functions of `x` alone (l.1108–1109):
  `integral_sub_maxwellianProjection_mul` (`⟨f − Π f, a⟩_𝓗 = 0` for every `a ∈ L²(𝕋ⁿ)`);
- the projection of the centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` (`centeredProfile`,
  graph node `eq:approx-1`, l.1076–1081) is the marginal `m(x) = ∫ ρ(x, v) dv` (`marginal`, graph
  node `sec:intro.main-results#marginal`, l.312–315), `Π φ = m` (l.1110–1111):
  `maxwellianProjection_centeredProfile`.

The measure `M(y) dx dy` is the product of `dx` on the cell and the standard Gaussian probability
measure `M(y) dy`. Self-adjointness and orthogonality are therefore Fubini's theorem, and `Π f ∈ 𝓗`
follows from the Cauchy–Schwarz inequality `(Π f)² ≤ Π (f²)` of the probability measure `M(y) dy`;
the source gives only the reason `∫ M dy = 1` (graph node `ext:gaussian-moments`). The identities
`Π a = a` and `Π φ = m` hold at every `x`, for arbitrary functions and without integrability
assumptions: the first is `∫ M dy = 1`, and the second is the translation `v = b(x) + y` at fixed
`x` (graph node `sec:approximation#centered-change-of-variables`, l.1095), which leaves the Bochner
integral of every function unchanged.
-/

public section

open MeasureTheory

namespace StationaryKFP

variable {n : ℕ}

/-! ### The Gaussian measure in the velocity variable -/

/-- The standard Gaussian measure `M(y) dy` on `ℝⁿ`. -/
private noncomputable def velocityGaussian : Measure (Vec n) :=
  volume.withDensity fun y => ENNReal.ofReal (maxwellian y)

private theorem measurable_ofReal_maxwellian :
    Measurable fun y : Vec n => ENNReal.ofReal (maxwellian y) :=
  ENNReal.measurable_ofReal.comp contDiff_maxwellian.continuous.measurable

/-- `M(y) dy` is a probability measure, since `∫ M dy = 1`. -/
private theorem isProbabilityMeasure_velocityGaussian :
    IsProbabilityMeasure (velocityGaussian : Measure (Vec n)) := by
  constructor
  have hM : Integrable (maxwellian : Vec n → ℝ) := by
    simpa using integrable_one_add_norm_pow_mul_maxwellian (n := n) 0
  rw [velocityGaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ fun y => (maxwellian_pos y).le),
    integral_maxwellian, ENNReal.ofReal_one]

attribute [local instance] isProbabilityMeasure_velocityGaussian

/-- `M(y) dx dy` is the product of `dx` on the cell and `M(y) dy`. -/
private theorem gaussianPhaseMeasure_eq_prod :
    (gaussianPhaseMeasure : Measure (Vec n × Vec n)) = torusVolume.prod velocityGaussian := by
  rw [velocityGaussian, prod_withDensity_right measurable_ofReal_maxwellian, gaussianPhaseMeasure,
    phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- `Π f(x)` is the integral of `f(x, ·)` against `M(y) dy`. -/
private theorem maxwellianProjection_eq_integral (f : Vec n × Vec n → ℝ) (x : Vec n) :
    maxwellianProjection f x = ∫ y, f (x, y) ∂velocityGaussian := by
  rw [velocityGaussian, integral_withDensity_eq_integral_toReal_smul measurable_ofReal_maxwellian
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), maxwellianProjection]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul, mul_comm]

/-- The Cauchy–Schwarz inequality `(∫ g M dy)² ≤ ∫ g² M dy` of the probability measure
`M(y) dy`, which is the nonnegativity of the variance. -/
private theorem sq_integral_le_integral_sq {g : Vec n → ℝ} (hg : MemLp g 2 velocityGaussian) :
    (∫ y, g y ∂velocityGaussian) ^ 2 ≤ ∫ y, g y ^ 2 ∂velocityGaussian := by
  have h := ProbabilityTheory.variance_nonneg g velocityGaussian
  rw [ProbabilityTheory.variance_eq_sub hg, sub_nonneg] at h
  exact h

/-- `Π` maps `𝓗` to `L²(𝕋ⁿ)`, since `(Π f)² ≤ Π (f²)`. -/
private theorem memLp_maxwellianProjection_torus {f : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 (torusVolume.prod velocityGaussian)) :
    MemLp (maxwellianProjection f) 2 torusVolume := by
  have hP : maxwellianProjection f = fun x => ∫ y, f (x, y) ∂velocityGaussian :=
    funext (maxwellianProjection_eq_integral f)
  have hmeas : AEStronglyMeasurable (maxwellianProjection f) torusVolume := by
    rw [hP]
    exact hf.aestronglyMeasurable.integral_prod_right'
  have hf2 : Integrable (fun p => f p ^ 2) (torusVolume.prod velocityGaussian) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hf2.integral_prod_left.mono' (hmeas.pow 2) ?_
  filter_upwards [hf2.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with x hx hx'
  rw [Real.norm_of_nonneg (sq_nonneg _), hP]
  exact sq_integral_le_integral_sq ((memLp_two_iff_integrable_sq hx').2 hx)

/-- For `f, g ∈ 𝓗`, `⟨Π f, g⟩_𝓗 = ∫ Π f Π g dx` (Fubini). -/
private theorem integral_maxwellianProjection_mul_eq {f g : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 (torusVolume.prod velocityGaussian))
    (hg : MemLp g 2 (torusVolume.prod velocityGaussian)) :
    ∫ p, maxwellianProjection f p.1 * g p ∂(torusVolume.prod velocityGaussian) =
      ∫ x, maxwellianProjection f x * maxwellianProjection g x ∂torusVolume := by
  have hint : Integrable (fun p => maxwellianProjection f p.1 * g p)
      (torusVolume.prod velocityGaussian) :=
    ((memLp_maxwellianProjection_torus hf).comp_fst velocityGaussian).integrable_mul hg
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_const_mul, maxwellianProjection_eq_integral g x]

/-! ### The projection onto functions of `x` -/

/-- The projection of the centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` is the marginal,
`Π φ = m` (graph node `sec:approximation#Pi-orthogonal`, l.1110–1111 of `main-ndim-projection.tex`,
with `φ` from `eq:approx-1`, l.1076–1081, and the marginal `m(x) = ∫ ρ(x, v) dv` of l.312–315). -/
theorem maxwellianProjection_centeredProfile (b : Vec n → Vec n) (ρ : Vec n × Vec n → ℝ)
    (x : Vec n) : maxwellianProjection (centeredProfile b ρ) x = marginal ρ x := by
  simp only [maxwellianProjection, marginal, centeredProfile]
  rw [← integral_add_left_eq_self (μ := volume) (fun v => ρ (x, v)) (b x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [div_mul_cancel₀ _ (maxwellian_pos y).ne']

/-- `Π` fixes the functions of `x` alone, `Π a = a`, since `∫ M dy = 1` (graph node
`sec:approximation#Pi-orthogonal`, l.1106–1109 of `main-ndim-projection.tex`). -/
theorem maxwellianProjection_fun_fst (a : Vec n → ℝ) (x : Vec n) :
    maxwellianProjection (fun p => a p.1) x = a x := by
  simp only [maxwellianProjection]
  rw [integral_const_mul, integral_maxwellian, mul_one]

/-- `Π` is idempotent, `Π Π f = Π f` (graph node `sec:approximation#Pi-orthogonal`,
l.1106–1107 of `main-ndim-projection.tex`). -/
theorem maxwellianProjection_maxwellianProjection (f : Vec n × Vec n → ℝ) (x : Vec n) :
    maxwellianProjection (fun p => maxwellianProjection f p.1) x =
      maxwellianProjection f x :=
  maxwellianProjection_fun_fst (maxwellianProjection f) x

/-- `Π` maps `𝓗` to `𝓗` (graph node `sec:approximation#Pi-orthogonal`, l.1106–1107 of
`main-ndim-projection.tex`, with `𝓗 = L²(M(y) dx dy)` of l.1089–1094). -/
theorem memLp_maxwellianProjection {f : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 gaussianPhaseMeasure) :
    MemLp (fun p => maxwellianProjection f p.1) 2 gaussianPhaseMeasure := by
  rw [gaussianPhaseMeasure_eq_prod] at hf ⊢
  exact (memLp_maxwellianProjection_torus hf).comp_fst velocityGaussian

/-- `Π` is self-adjoint on `𝓗`, `⟨Π f, g⟩_𝓗 = ⟨f, Π g⟩_𝓗` (graph node
`sec:approximation#Pi-orthogonal`, l.1106–1107 of `main-ndim-projection.tex`). -/
theorem integral_maxwellianProjection_mul {f g : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 gaussianPhaseMeasure) (hg : MemLp g 2 gaussianPhaseMeasure) :
    ∫ p, maxwellianProjection f p.1 * g p ∂gaussianPhaseMeasure =
      ∫ p, f p * maxwellianProjection g p.1 ∂gaussianPhaseMeasure := by
  rw [gaussianPhaseMeasure_eq_prod] at hf hg ⊢
  simp_rw [mul_comm (f _)]
  rw [integral_maxwellianProjection_mul_eq hf hg, integral_maxwellianProjection_mul_eq hg hf]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- `Π` is the orthogonal projection onto the functions of `x` alone: `f − Π f` is orthogonal in
`𝓗` to every `a ∈ L²(𝕋ⁿ)` (graph node `sec:approximation#Pi-orthogonal`, l.1108–1109 of
`main-ndim-projection.tex`). -/
theorem integral_sub_maxwellianProjection_mul {f : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 gaussianPhaseMeasure) {a : Vec n → ℝ} (ha : MemLp a 2 torusVolume) :
    ∫ p, (f p - maxwellianProjection f p.1) * a p.1 ∂gaussianPhaseMeasure = 0 := by
  have ha' : MemLp (fun p : Vec n × Vec n => a p.1) 2 gaussianPhaseMeasure := by
    rw [gaussianPhaseMeasure_eq_prod]
    exact ha.comp_fst velocityGaussian
  have h₁ : Integrable (fun p => f p * a p.1) gaussianPhaseMeasure := hf.integrable_mul ha'
  have h₂ : Integrable (fun p => maxwellianProjection f p.1 * a p.1) gaussianPhaseMeasure :=
    (memLp_maxwellianProjection hf).integrable_mul ha'
  have h := integral_maxwellianProjection_mul hf ha'
  simp only [maxwellianProjection_fun_fst] at h
  simp_rw [sub_mul]
  rw [integral_sub h₁ h₂, h, sub_self]

end StationaryKFP
