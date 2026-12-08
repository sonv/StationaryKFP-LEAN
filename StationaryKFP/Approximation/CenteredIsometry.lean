/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.CenteredVariables
import StationaryKFP.Gaussian.Basic

/-!
# The centered isometry between `L²(M_b⁻¹)` and `𝓗`

Graph node `eq:centered-isometry` of `main-ndim-projection.tex` (commit `1f1676f`,
l.1093–1105), with the Gaussian `M`, the local Maxwellian `M_b(x, v) = M(v − b(x))` and the
weighted norm `‖Ψ‖²_{L²(M_b⁻¹)} = ∫∫ |Ψ|² / M_b dx dv` of l.260–278. The change of variables
`(x, v) ↦ (x, v − b(x))` has unit Jacobian (l.1095), so the centering map
`Ψ ↦ Ψ(x, b(x) + y) / M(y)` is an isometry from `L²(M_b⁻¹)` onto
`𝓗 = L²(𝕋ⁿ × ℝⁿ; M(y) dx dy)` (l.1096–1097):

- `weightedL2Norm_eq_eLpNorm_centered`: `‖Ψ‖_{L²(M_b⁻¹)} = ‖Ψ(x, b(x) + y) / M(y)‖_𝓗`;
- `exists_weightedL2Norm_eq_of_centered`: every `f` is the centered image of
  `Ψ(x, v) = M_b(x, v) f(x, v − b(x))`, so the isometry is onto;
- `weightedL2Norm_sub_localMaxwellian_mul`: `‖ρ − M_b a‖_{L²(M_b⁻¹)} = ‖φ − a‖_𝓗`, where
  `φ = centeredProfile b ρ` (first identity of `eq:centered-isometry`, l.1100–1101);
- `weightedL2Norm_localMaxwellian_mul`: `‖M_b a‖_{L²(M_b⁻¹)} = ‖a‖_{L²}` (second identity,
  l.1103), since the centered image of `M_b a` is `a` and `∫ M dy = 1`.

The unit Jacobian is `measurePreserving_centering` (graph node
`sec:approximation#centered-change-of-variables`) and `∫ M dy = 1` is `integral_maxwellian`
(graph node `ext:gaussian-moments`). The first identity is stated for an arbitrary measurable `ρ`
in place of the stationary density `ρ_∞^ε`, with its centered profile in place of `φ_∞^ε`
(`eq:approx-1`). Both sides of each identity are `ℝ≥0∞`-valued norms, so the identities hold for
all measurable `Ψ`, `ρ` and `a`, finite or not. In particular they need no integrability
assumption, such as the membership `ρ ∈ L²(M_b⁻¹)` that the source leaves unstated. Earlier
proofs of the isometry and of both identities, by Tonelli's theorem on `(0,1)ⁿ × ℝⁿ`, are in
`StationaryKFP.Examples.DefinitionChecks`, made when the definitions were approved (2026-11-10).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace StationaryKFP

variable {n : ℕ}

private theorem continuous_maxwellian : Continuous (maxwellian : Vec n → ℝ) :=
  contDiff_maxwellian.continuous

private theorem measurable_localMaxwellian {b : Vec n → Vec n} (hb : Measurable b) :
    Measurable (localMaxwellian b) :=
  continuous_maxwellian.measurable.comp (measurable_snd.sub (hb.comp measurable_fst))

private theorem integrable_maxwellian : Integrable (maxwellian : Vec n → ℝ) :=
  Integrable.of_integral_ne_zero (by rw [integral_maxwellian]; norm_num)

/-- `dx dv` on `𝕋ⁿ × ℝⁿ` is the product of `dx` on the cell `(0,1)ⁿ` and `dv` on `ℝⁿ`. -/
private theorem phaseVolume_eq_prod :
    (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
  rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- Since `∫ M dy = 1`, the position marginal of `M(y) dx dy` is `dx`. -/
private theorem measurePreserving_fst_gaussianPhaseMeasure :
    MeasurePreserving Prod.fst (gaussianPhaseMeasure : Measure (Vec n × Vec n)) torusVolume := by
  have hd : Measurable fun y : Vec n => ENNReal.ofReal (maxwellian y) :=
    continuous_maxwellian.measurable.ennreal_ofReal
  have : IsProbabilityMeasure
      (volume.withDensity fun y : Vec n => ENNReal.ofReal (maxwellian y)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_maxwellian
        (ae_of_all _ fun y => (maxwellian_pos y).le), integral_maxwellian, ENNReal.ofReal_one]⟩
  rw [gaussianPhaseMeasure, phaseVolume_eq_prod, ← prod_withDensity_right hd]
  exact measurePreserving_fst

/-- The centering map `Ψ ↦ Ψ(x, b(x) + y) / M(y)` is an isometry from `L²(M_b⁻¹)` to `𝓗`
(graph node `eq:centered-isometry`, l.1095–1097 of `main-ndim-projection.tex`): the change of
variables `(x, y) ↦ (x, b(x) + y)` has unit Jacobian, and `M_b(x, b(x) + y) = M(y)`. -/
theorem weightedL2Norm_eq_eLpNorm_centered {b : Vec n → Vec n} (hb : Measurable b)
    {Ψ : Vec n × Vec n → ℝ} (hΨ : Measurable Ψ) :
    weightedL2Norm b Ψ =
      eLpNorm (fun p => Ψ (p.1, b p.1 + p.2) / maxwellian p.2) 2 gaussianPhaseMeasure := by
  have hΦ : Measurable fun p : Vec n × Vec n => Ψ (p.1, b p.1 + p.2) / maxwellian p.2 :=
    (hΨ.comp (measurable_fst.prodMk ((hb.comp measurable_fst).add measurable_snd))).div
      (continuous_maxwellian.measurable.comp measurable_snd)
  have hd : Measurable fun p : Vec n × Vec n => ENNReal.ofReal ((localMaxwellian b p)⁻¹) :=
    (measurable_localMaxwellian hb).inv.ennreal_ofReal
  have hd' : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
    (continuous_maxwellian.measurable.comp measurable_snd).ennreal_ofReal
  -- `(x, y) ↦ (x, y − (−b)(x))` preserves `dx dy` on `𝕋ⁿ × ℝⁿ` (unit Jacobian)
  rw [weightedL2Norm, inverseMaxwellianMeasure, gaussianPhaseMeasure,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hΨ.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hΦ.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd (hΨ.enorm.pow_const _),
    lintegral_withDensity_eq_lintegral_mul _ hd' (hΦ.enorm.pow_const _),
    ← (measurePreserving_centering hb.neg).lintegral_comp (hd.mul (hΨ.enorm.pow_const _))]
  congr 1
  refine lintegral_congr fun p => ?_
  have hpos : 0 < maxwellian p.2 := maxwellian_pos p.2
  simp only [Pi.mul_apply, Pi.neg_apply, sub_neg_eq_add, localMaxwellian, add_sub_cancel_right,
    ENNReal.toReal_ofNat]
  rw [add_comm p.2 (b p.1), Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hpos.le]
  congr 1
  rw [Real.rpow_two, Real.rpow_two, abs_div, abs_of_pos hpos, div_pow, sq_abs]
  field_simp

/-- The isometry `Ψ ↦ Ψ(x, b(x) + y) / M(y)` is onto `𝓗` (graph node `eq:centered-isometry`,
l.1096–1097 of `main-ndim-projection.tex`): every `f(x, y)` is the centered image of
`Ψ(x, v) = M_b(x, v) f(x, v − b(x))`, and then `‖Ψ‖_{L²(M_b⁻¹)} = ‖f‖_𝓗`. -/
theorem exists_weightedL2Norm_eq_of_centered {b : Vec n → Vec n} (hb : Measurable b)
    {f : Vec n × Vec n → ℝ} (hf : Measurable f) :
    ∃ Ψ : Vec n × Vec n → ℝ, Measurable Ψ ∧
      (∀ p, Ψ (p.1, b p.1 + p.2) / maxwellian p.2 = f p) ∧
      weightedL2Norm b Ψ = eLpNorm f 2 gaussianPhaseMeasure := by
  have hΨ : Measurable fun p : Vec n × Vec n => localMaxwellian b p * f (p.1, p.2 - b p.1) :=
    (measurable_localMaxwellian hb).mul
      (hf.comp (measurable_fst.prodMk (measurable_snd.sub (hb.comp measurable_fst))))
  have himage : ∀ p : Vec n × Vec n,
      localMaxwellian b (p.1, b p.1 + p.2) * f (p.1, b p.1 + p.2 - b p.1) / maxwellian p.2 =
        f p := by
    intro p
    simp only [localMaxwellian, add_sub_cancel_left]
    field_simp [(maxwellian_pos p.2).ne']
  refine ⟨_, hΨ, himage, ?_⟩
  rw [weightedL2Norm_eq_eLpNorm_centered hb hΨ, funext himage]

/-- First identity of `eq:centered-isometry` (graph node `eq:centered-isometry`, l.1100–1101 of
`main-ndim-projection.tex`): `‖ρ − M_b a‖_{L²(M_b⁻¹)} = ‖φ − a‖_𝓗`, where
`φ(x, y) = ρ(x, b(x) + y) / M(y)` is the centered profile of `ρ`, since the centered image of
`M_b a` is the `y`-independent function `a`. -/
theorem weightedL2Norm_sub_localMaxwellian_mul {b : Vec n → Vec n} (hb : Measurable b)
    {ρ : Vec n × Vec n → ℝ} (hρ : Measurable ρ) {a : Vec n → ℝ} (ha : Measurable a) :
    weightedL2Norm b (fun p => ρ p - localMaxwellian b p * a p.1) =
      eLpNorm (fun p => centeredProfile b ρ p - a p.1) 2 gaussianPhaseMeasure := by
  have hΨ : Measurable fun p : Vec n × Vec n => ρ p - localMaxwellian b p * a p.1 :=
    hρ.sub ((measurable_localMaxwellian hb).mul (ha.comp measurable_fst))
  rw [weightedL2Norm_eq_eLpNorm_centered hb hΨ]
  congr 1
  funext p
  simp only [centeredProfile, localMaxwellian, add_sub_cancel_left]
  field_simp [(maxwellian_pos p.2).ne']

/-- Second identity of `eq:centered-isometry` (graph node `eq:centered-isometry`, l.1103 of
`main-ndim-projection.tex`): `‖M_b a‖_{L²(M_b⁻¹)} = ‖a‖_{L²(𝕋ⁿ)}`, since the centered image of
`M_b a` is the `y`-independent function `a` and `∫ M dy = 1`. -/
theorem weightedL2Norm_localMaxwellian_mul {b : Vec n → Vec n} (hb : Measurable b)
    {a : Vec n → ℝ} (ha : Measurable a) :
    weightedL2Norm b (fun p => localMaxwellian b p * a p.1) = torusL2Norm a := by
  have hΨ : Measurable fun p : Vec n × Vec n => localMaxwellian b p * a p.1 :=
    (measurable_localMaxwellian hb).mul (ha.comp measurable_fst)
  have himage : (fun p : Vec n × Vec n =>
      localMaxwellian b (p.1, b p.1 + p.2) * a p.1 / maxwellian p.2) = a ∘ Prod.fst := by
    funext p
    simp only [localMaxwellian, add_sub_cancel_left, Function.comp_apply]
    field_simp [(maxwellian_pos p.2).ne']
  rw [weightedL2Norm_eq_eLpNorm_centered hb hΨ, himage, torusL2Norm]
  exact eLpNorm_comp_measurePreserving ha.aestronglyMeasurable
    measurePreserving_fst_gaussianPhaseMeasure

end StationaryKFP
