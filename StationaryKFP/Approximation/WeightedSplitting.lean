/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.CenteredIsometry
import StationaryKFP.Approximation.Projection
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.SobolevBridges

/-!
# The splitting of the weighted error

The orthogonal splitting `eq:intro-splitting` of `main-ndim-projection.tex` (commit `1f1676f`,
l.312–322, proof l.1095–1118). For a normalized smooth solution
`ρ` of `eq:stationary-kfp` with marginal `m(x) = ∫ ρ(x, v) dv` and every `a ∈ L²(𝕋ⁿ)`,
`‖ρ − M_b a‖²_{L²(M_b⁻¹)} = ‖m − a‖²_{L²} + ‖ρ − M_b m‖²_{L²(M_b⁻¹)}`
(`weightedL2Norm_sub_localMaxwellian_mul_sq`), for every real `ε`.

The route is the source's.
* The centered isometry `eq:centered-isometry` (l.1095–1105,
  `weightedL2Norm_sub_localMaxwellian_mul`) turns both weighted norms into the `𝓗`
  norms `‖φ − a‖_𝓗` and `‖φ − m‖_𝓗`, where `φ(x, y) = ρ(x, b(x) + y) / M(y)` is the centered
  profile and `𝓗 = L²(M(y) dx dy)`. The isometry is stated for measurable `a`, while
  `a ∈ L²(𝕋ⁿ)` is only almost everywhere strongly measurable. So `a` is first replaced by a
  measurable representative `a'`, equal to `a` almost everywhere on the cell. This changes
  neither side: `ρ − M_b a` and `ρ − M_b a'` agree almost everywhere for `dx dv` on `𝕋ⁿ × ℝⁿ`,
  hence for `M_b⁻¹ dx dv`, and `m − a = m − a'` almost everywhere on the cell. The
  measurability of `b` and `ρ` comes from their smoothness.
* The projection of the centered profile is the marginal, `Π φ = m` (l.1110–1111;
  `maxwellianProjection_centeredProfile`), and `∫ M dy = 1`, so `Π (φ − a') = m − a'`. The
  orthogonal splitting `f = Π f + (I − Π) f` in `𝓗` (Pythagoras,
  `integral_sq_eq_integral_maxwellianProjection_sq_add`) at `f = φ − a'` gives
  `‖φ − a'‖²_𝓗 = ‖m − a'‖²_{L²} + ‖φ − m‖²_𝓗` (l.1112–1117).
* The norms are finite: `φ ∈ 𝓗` (`MemSM.memLp`), `m = Π φ` is continuous
  (`MemSM.contDiff_maxwellianProjection`), hence in `L²(𝕋ⁿ)`, and a function of `x` alone in
  `L²(𝕋ⁿ)` lies in `𝓗`, since `M(y) dy` is a probability measure. So each `ℝ≥0∞`-valued norm is
  the square root of a finite real integral (`eLpNorm_two_eq_ofReal_sqrt_integral_sq`),
  and the identity of real integrals passes to the squared norms.

The membership `MemSM (centeredProfile b ρ)` is the explicit premise of ruling R1, in place of
`lem:stationary-kinetic-smoothness` and the edges to `app:weighted-smoothness#phi-in-SM` and
`#kfp-unique`. Of `IsKineticStationaryDensity b ε ρ` the proof uses only the measurability of `ρ`
(its smoothness); the kinetic equation and the mass of `ρ` are not used. Nothing assumes the
Hairer–Pavliotis results or the uniqueness of `ρ`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- `Π (f − a) = Π f − a` for a function `a` of `x` alone, at every `x` where the fiber
`y ↦ f(x, y) M(y)` is integrable, since `∫ M dy = 1`. -/
private theorem maxwellianProjection_sub_fun_fst {f : Vec n × Vec n → ℝ} {x : Vec n}
    (hf : Integrable fun y => f (x, y) * maxwellian y) (a : Vec n → ℝ) :
    maxwellianProjection (fun p => f p - a p.1) x = maxwellianProjection f x - a x := by
  have hM : Integrable (maxwellian : Vec n → ℝ) :=
    Integrable.of_integral_ne_zero (by rw [integral_maxwellian]; exact one_ne_zero)
  change ∫ y, (f (x, y) - a x) * maxwellian y = (∫ y, f (x, y) * maxwellian y) - a x
  simp_rw [sub_mul]
  rw [integral_sub hf (hM.const_mul (a x)), integral_const_mul, integral_maxwellian, mul_one]

/-- **The orthogonal splitting of the weighted kinetic error** (graph node `eq:intro-splitting`,
l.312–322, proof l.1095–1118): for a normalized smooth solution `ρ` of `eq:stationary-kfp` whose
centered profile lies in `𝒮_M` (ruling R1), with marginal `m`, and every `a ∈ L²(𝕋ⁿ)`,
`‖ρ − M_b a‖²_{L²(M_b⁻¹)} = ‖m − a‖²_{L²} + ‖ρ − M_b m‖²_{L²(M_b⁻¹)}`, for every real `ε`. -/
theorem weightedL2Norm_sub_localMaxwellian_mul_sq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hρ : IsKineticStationaryDensity b ε ρ)
    (hφ : MemSM (centeredProfile b ρ)) {a : Vec n → ℝ} (ha : MemLp a 2 torusVolume) :
    weightedL2Norm b (fun p => ρ p - localMaxwellian b p * a p.1) ^ 2 =
      torusL2Norm (fun x => marginal ρ x - a x) ^ 2 +
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 := by
  -- a measurable representative `a'` of `a`
  obtain ⟨a', ha'm, haa'⟩ : ∃ a' : Vec n → ℝ, Measurable a' ∧ a =ᵐ[torusVolume] a' :=
    ⟨ha.aestronglyMeasurable.mk a, ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      ha.aestronglyMeasurable.ae_eq_mk⟩
  have ha' : MemLp a' 2 torusVolume := ha.ae_eq haa'
  -- replacing `a` by `a'` changes neither side
  have hW : weightedL2Norm b (fun p => ρ p - localMaxwellian b p * a p.1) =
      weightedL2Norm b (fun p => ρ p - localMaxwellian b p * a' p.1) := by
    have h₁ : (fun p : Vec n × Vec n => a p.1) =ᵐ[phaseVolume] fun p => a' p.1 := by
      rw [phaseVolume_eq_torusVolume_prod]
      exact Measure.quasiMeasurePreserving_fst.ae_eq_comp haa'
    have h₂ : (fun p => ρ p - localMaxwellian b p * a p.1) =ᵐ[inverseMaxwellianMeasure b]
        fun p => ρ p - localMaxwellian b p * a' p.1 := by
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_eq h₁] with p hp
      rw [hp]
    exact eLpNorm_congr_ae h₂
  have hT : torusL2Norm (fun x => marginal ρ x - a x) =
      torusL2Norm (fun x => marginal ρ x - a' x) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [haa'] with x hx
    rw [hx]
  -- the marginal is `Π φ`, hence continuous
  have hm : marginal ρ = maxwellianProjection (centeredProfile b ρ) :=
    funext fun x => (maxwellianProjection_centeredProfile b ρ x).symm
  have hmc : Continuous (marginal ρ) := by
    rw [hm]
    exact hφ.contDiff_maxwellianProjection.continuous
  -- the centered isometry, at `a'` and at `m`
  rw [hW, hT, weightedL2Norm_sub_localMaxwellian_mul hb.continuous.measurable
      hρ.1.continuous.measurable ha'm,
    weightedL2Norm_sub_localMaxwellian_mul hb.continuous.measurable hρ.1.continuous.measurable
      hmc.measurable]
  -- every norm is finite
  have hm2 : MemLp (marginal ρ) 2 torusVolume := memLp_torus_of_continuous hmc
  have hd : MemLp (fun x => marginal ρ x - a' x) 2 torusVolume := hm2.sub ha'
  have ha'γ : MemLp (fun p : Vec n × Vec n => a' p.1) 2 gaussianPhaseMeasure := by
    rw [gaussianPhaseMeasure_eq_torusVolume_prod]
    exact ha'.comp_fst gaussianVelocityMeasure
  have hmγ : MemLp (fun p : Vec n × Vec n => marginal ρ p.1) 2 gaussianPhaseMeasure := by
    rw [gaussianPhaseMeasure_eq_torusVolume_prod]
    exact hm2.comp_fst gaussianVelocityMeasure
  have hf : MemLp (fun p => centeredProfile b ρ p - a' p.1) 2 gaussianPhaseMeasure :=
    hφ.memLp.sub ha'γ
  have hg : MemLp (fun p => centeredProfile b ρ p - marginal ρ p.1) 2 gaussianPhaseMeasure :=
    hφ.memLp.sub hmγ
  -- `Π (φ − a') = m − a'`, and Pythagoras in `𝓗`
  have hproj : ∀ x, maxwellianProjection (fun p => centeredProfile b ρ p - a' p.1) x =
      marginal ρ x - a' x := fun x => by
    rw [maxwellianProjection_sub_fun_fst (integrable_fiber_mul_maxwellian hφ x),
      maxwellianProjection_centeredProfile]
  have hpyth := integral_sq_eq_integral_maxwellianProjection_sq_add hf
    (by rw [funext hproj]; exact hd)
  simp only [hproj, sub_sub_sub_cancel_right] at hpyth
  -- the norms as real integrals
  have hI₁ : 0 ≤ ∫ x, (marginal ρ x - a' x) ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  have hI₂ : 0 ≤ ∫ p, (centeredProfile b ρ p - marginal ρ p.1) ^ 2 ∂gaussianPhaseMeasure :=
    integral_nonneg fun p => sq_nonneg _
  change eLpNorm _ 2 gaussianPhaseMeasure ^ 2 =
    eLpNorm (fun x => marginal ρ x - a' x) 2 torusVolume ^ 2 + eLpNorm _ 2 gaussianPhaseMeasure ^ 2
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hf, eLpNorm_two_eq_ofReal_sqrt_integral_sq hd,
    eLpNorm_two_eq_ofReal_sqrt_integral_sq hg, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _), Real.sq_sqrt hI₁, Real.sq_sqrt hI₂,
    ← ENNReal.ofReal_add hI₁ hI₂, hpyth]

end StationaryKFP
