/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Approximation.ProfileEquation
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.ProfileSmoothness
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The error has zero total mass

This module formalizes the graph node `prop:stationary-profile#zero-mass` of
`main-ndim-projection.tex` (commit `1f1676f`), the second identity of
`eq:stationary-error-equation` (statement l.1553–1558, proof l.1583–1584): the error
`h^ε = φ_∞^ε − f_∞^ε` (l.1548–1551) between the centered profile
`φ(x, y) = ρ(x, b(x) + y) / M(y)` of the normalized stationary kinetic density `ρ`
(`centeredProfile`, `eq:approx-1`, l.1076–1081) and the first-order profile `f = u + ε g[u]` of
the normalized solution `u` of `eq:stationary-approx` (`firstOrderProfile`, l.1383–1386) has zero
total mass, `∫_{𝕋ⁿ × ℝⁿ} h^ε M dx dy = 0`. The integrals against
`M(y) dx dy` are integrals over `gaussianPhaseMeasure`, and `dx dv` on `𝕋ⁿ × ℝⁿ` is `phaseVolume`.

- `integral_centeredProfile_gaussianPhaseMeasure`: `∫∫ φ M dx dy = ∫∫ ρ dx dv` for continuous `b`
  and `ρ`. Since `M > 0`, `φ(x, y) M(y) = ρ(x, b(x) + y)`, and the shear `(x, y) ↦ (x, b(x) + y)`
  preserves `dx dv` on `𝕋ⁿ × ℝⁿ`: at each `x` it is the translation `v = b(x) + y`, and its
  inverse is the change of variables `(x, v) ↦ (x, v − b(x))` with unit Jacobian of l.1095. The
  shear is a measurable equivalence, so the identity holds whether or not `ρ` is integrable (the
  continuity of `ρ` is not used), and `φ` is `M dx dy`-integrable whenever `ρ` is
  `dx dv`-integrable. The source's route, `∫∫ φ M dx dy = ∫ Π φ dx = ∫ m dx` with `Π φ = m`
  (graph node `sec:approximation#Pi-orthogonal`, l.1110–1111) and Fubini's theorem, gives the same
  identity for integrable `ρ`.
- `integral_firstOrderProfile_gaussianPhaseMeasure`: `∫∫ (a + ε g[a]) M dx dy = ∫_{𝕋ⁿ} a dx` for
  a smooth periodic density `a`, by Fubini's theorem for `M(y) dx dy = dx ⊗ M(y) dy` and
  `Π (a + ε g[a]) = a` (`maxwellianProjection_firstOrderProfile`, graph node
  `prop:stationary-profile#mass-flux`: `∫ M dy = 1` and `Π g[a] = 0`). The profile is integrable
  because it belongs to `𝒮_M ⊂ 𝓗` (`memSM_firstOrderProfile`) and `M(y) dx dy` is
  finite.
- `integral_centeredProfile_sub_firstOrderProfile_eq_zero`: the node. The mass normalizations
  `∫∫ ρ dx dv = 1` and `∫ u dx = 1` give `∫∫ h^ε M dx dy = 1 − 1 = 0`. Here `ρ` is
  `dx dv`-integrable because its integral is `1 ≠ 0`, so `φ ∈ L¹(M dx dy)`.

The node holds for every real `ε`; the source fixes `ε > 0`. The density `ρ` enters only through
its frozen class `IsKineticStationaryDensity` (`Defs`): its normalization `∫∫ ρ dx dv = 1`
(`hρ.2.2.2`), and its smoothness (`hρ.1`) for the continuity that the statement of the first
identity asks for. The smoothness and periodicity of the solution `u` are part of its frozen
solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`), and its
normalization is `hu.2.2.2`. Positivity of `u` is not used, and nothing assumes the Krein–Rutman
theorem, the strong maximum principle, elliptic regularity, or the existence or uniqueness of the
solution: the solution enters only through its hypothesis `hu`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-! ## The shear `(x, y) ↦ (x, b(x) + y)` -/

/-- For a measurable `b`, the shear `(x, y) ↦ (x, b(x) + y)` of `ℝⁿ × ℝⁿ` is a measurable
embedding: it is a measurable equivalence with inverse `(x, v) ↦ (x, −b(x) + v)`. -/
private theorem measurableEmbedding_shear {b : Vec n → Vec n} (hb : Measurable b) :
    MeasurableEmbedding fun p : Vec n × Vec n => (p.1, b p.1 + p.2) :=
  MeasurableEquiv.measurableEmbedding
    { toFun := fun p => (p.1, b p.1 + p.2)
      invFun := fun p => (p.1, -b p.1 + p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk ((hb.comp measurable_fst).add measurable_snd)
      measurable_invFun :=
        measurable_fst.prodMk ((hb.comp measurable_fst).neg.add measurable_snd) }

/-- For a measurable `b`, the shear `(x, y) ↦ (x, b(x) + y)` preserves `dx dv` on `𝕋ⁿ × ℝⁿ`: at
each `x` it is a translation of `ℝⁿ`, which preserves `dv`. This is the unit Jacobian of the
change of variables `(x, v) ↦ (x, v − b(x))` of l.1095. -/
private theorem measurePreserving_shear {b : Vec n → Vec n} (hb : Measurable b) :
    MeasurePreserving (fun p : Vec n × Vec n => (p.1, b p.1 + p.2)) phaseVolume phaseVolume := by
  rw [phaseVolume_eq_torusVolume_prod]
  exact (MeasurePreserving.id torusVolume).skew_product (g := fun x y => b x + y)
    ((hb.comp measurable_fst).add measurable_snd)
    (ae_of_all _ fun x => (measurePreserving_add_left volume (b x)).map_eq)

/-! ## The centered profile -/

/-- The density `M(y)` of `M(y) dx dy` with respect to `dx dy` is measurable. -/
private theorem measurable_ofReal_maxwellian_snd :
    Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
  measurable_ofReal_maxwellian.comp measurable_snd

/-- `M(y) φ(x, y) = ρ(x, b(x) + y)`, since `M > 0`. -/
private theorem toReal_ofReal_maxwellian_smul_centeredProfile (b : Vec n → Vec n)
    (ρ : Vec n × Vec n → ℝ) (p : Vec n × Vec n) :
    (ENNReal.ofReal (maxwellian p.2)).toReal • centeredProfile b ρ p = ρ (p.1, b p.1 + p.2) := by
  change (ENNReal.ofReal (maxwellian p.2)).toReal • (ρ (p.1, b p.1 + p.2) / maxwellian p.2) = _
  rw [ENNReal.toReal_ofReal (maxwellian_pos p.2).le, smul_eq_mul, mul_comm,
    div_mul_cancel₀ _ (maxwellian_pos p.2).ne']

/-- The centered profile of a `dx dv`-integrable `ρ` is `M(y) dx dy`-integrable, for a
measurable `b`. -/
private theorem integrable_centeredProfile {b : Vec n → Vec n} (hb : Measurable b)
    {ρ : Vec n × Vec n → ℝ} (hρ : Integrable ρ phaseVolume) :
    Integrable (centeredProfile b ρ) gaussianPhaseMeasure := by
  rw [integrable_withDensity_iff_integrable_smul' measurable_ofReal_maxwellian_snd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [toReal_ofReal_maxwellian_smul_centeredProfile]
  exact ((measurePreserving_shear hb).integrable_comp_emb (measurableEmbedding_shear hb)).2 hρ

/-- **The Gaussian integral of the centered profile is the total mass** (graph node
`prop:stationary-profile#zero-mass`; proof of `prop:stationary-profile`, l.1583–1584, with
`eq:approx-1`, l.1076–1081): for continuous `b` and `ρ`, `∫∫ φ M dx dy = ∫∫ ρ dx dv`, where
`φ(x, y) = ρ(x, b(x) + y) / M(y)`. The continuity of `ρ` is not used: the shear
`(x, y) ↦ (x, b(x) + y)` is a measure-preserving measurable equivalence of `𝕋ⁿ × ℝⁿ`, so the
identity holds for every `ρ`, integrable or not. -/
theorem integral_centeredProfile_gaussianPhaseMeasure {b : Vec n → Vec n} (hb : Continuous b)
    {ρ : Vec n × Vec n → ℝ} (_hρ : Continuous ρ) :
    ∫ p, centeredProfile b ρ p ∂gaussianPhaseMeasure = ∫ p, ρ p ∂phaseVolume := by
  rw [integral_withDensity_eq_integral_toReal_smul measurable_ofReal_maxwellian_snd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [toReal_ofReal_maxwellian_smul_centeredProfile]
  exact (measurePreserving_shear hb.measurable).integral_comp
    (measurableEmbedding_shear hb.measurable) ρ

/-! ## The first-order profile -/

/-- A function of `𝒮_M` belongs to `𝓗 = L²(M(y) dx dy)`. -/
private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- The first-order profile `a + ε g[a]` of a smooth periodic density `a` is
`M(y) dx dy`-integrable: it belongs to `𝒮_M ⊂ 𝓗`, and `M(y) dx dy` is a finite measure. -/
private theorem integrable_firstOrderProfile {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (ε : ℝ) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : IsPeriodic a) :
    Integrable (firstOrderProfile b ε a) gaussianPhaseMeasure := by
  have h := memLp_of_memSM (memSM_firstOrderProfile hb hb_per ha ha_per ε)
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at h ⊢
  exact h.integrable one_le_two

/-- **The Gaussian integral of the first-order profile is the mass of the density** (graph node
`prop:stationary-profile#zero-mass`; proof of `prop:stationary-profile`, l.1583–1584):
`∫∫ (a + ε g[a]) M dx dy = ∫_{𝕋ⁿ} a dx`, since `Π g[a] = 0`, for a smooth periodic density
`a`. -/
theorem integral_firstOrderProfile_gaussianPhaseMeasure {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {a : Vec n → ℝ}
    (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    ∫ p, firstOrderProfile b ε a p ∂gaussianPhaseMeasure = ∫ x, a x ∂torusVolume := by
  have h := integrable_firstOrderProfile hb hb_per ε ha ha_per
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at h ⊢
  rw [integral_prod _ h]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (maxwellianProjection_eq_integral_gaussianVelocityMeasure _ x).symm.trans
      (maxwellianProjection_firstOrderProfile b ε a x))

/-! ## The error -/

/-- **The error has zero total mass** (graph node `prop:stationary-profile#zero-mass`;
`eq:stationary-error-equation`, second identity, l.1553–1558; proof l.1583–1584): for a
normalized stationary kinetic density `ρ` and a normalized smooth solution `u` of the corrected
approximation, with the same `b` and `ε`, the error `h = φ − f`, where `φ` is the centered
profile of `ρ` and `f = u + ε g[u]`, satisfies `∫_{𝕋ⁿ × ℝⁿ} h M dx dy = 0`. -/
theorem integral_centeredProfile_sub_firstOrderProfile_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} {ρ : Vec n × Vec n → ℝ}
    (hρ : IsKineticStationaryDensity b ε ρ) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    ∫ p, (centeredProfile b ρ p - firstOrderProfile b ε u p) ∂gaussianPhaseMeasure = 0 := by
  have hρ1 : Integrable ρ phaseVolume :=
    Integrable.of_integral_ne_zero (by rw [hρ.2.2.2]; exact one_ne_zero)
  rw [integral_sub (integrable_centeredProfile hb.continuous.measurable hρ1)
      (integrable_firstOrderProfile hb hb_per ε hu.1 hu.2.1),
    integral_centeredProfile_gaussianPhaseMeasure hb.continuous hρ.1.continuous,
    integral_firstOrderProfile_gaussianPhaseMeasure hb hb_per ε hu.1 hu.2.1, hρ.2.2.2, hu.2.2.2,
    sub_self]

end StationaryKFP
