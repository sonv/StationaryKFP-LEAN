/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import StationaryKFP.Gaussian.Basic
public import StationaryKFP.Torus.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The constant-flow example

For a constant background flow `b ≡ b₀`, the local Maxwellian `M_b` and `u ≡ 1` satisfy every
hypothesis that the frozen statements place on the stationary densities `ρ` and `u`, including
`eq:stationary-kfp`, total mass one and membership of the centered profile in `𝒮_M`
(`constant_flow_witness`). This guards the frozen statements against vacuity and checks the
normalizations of the definitions in `StationaryKFP.Defs`. These lemmas were first proved among the
checks made when the definitions and statements were approved (2026-11-10).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

theorem memSM_one : MemSM (fun _ : Vec n × Vec n => (1 : ℝ)) := by
  refine ⟨contDiff_const, fun _ _ _ => rfl, fun N k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [norm_iteratedFDeriv_zero, norm_one, mul_one]
    have hM : Continuous (maxwellian : Vec n → ℝ) := contDiff_maxwellian.continuous
    have hmeas : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
      ENNReal.measurable_ofReal.comp (hM.measurable.comp measurable_snd)
    have hcont : Continuous fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N := by fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable,
      integrable_withDensity_iff hmeas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hμ : (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
      rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ]
    have : IsFiniteMeasure (torusVolume : Measure (Vec n)) :=
      ⟨by simp [torusVolume, volume_unitCube]⟩
    rw [hμ]
    refine ((integrable_const (1 : ℝ)).mul_prod
      (integrable_one_add_norm_pow_mul_maxwellian (n := n) (2 * N))).congr
      (Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofReal (maxwellian_pos p.2).le]
    ring
  · have h0 : ∀ p : Vec n × Vec n,
        iteratedFDeriv ℝ k (fun _ : Vec n × Vec n => (1 : ℝ)) p = 0 := fun p => by
      rw [iteratedFDeriv_const_of_ne hk.ne']; rfl
    simp only [h0, norm_zero, mul_zero]
    exact MemLp.zero

/-- **Inhabitation witness for constant flows.** For `b ≡ b₀`, the local Maxwellian satisfies all
hypotheses placed on `ρ`, and `u ≡ 1` satisfies those placed on `u`. -/
theorem constant_flow_witness (b₀ : Vec n) (ε : ℝ) :
    IsKineticStationaryDensity (fun _ => b₀) ε (localMaxwellian fun _ => b₀) ∧
      MemSM (centeredProfile (fun _ => b₀) (localMaxwellian fun _ => b₀)) ∧
      IsCorrectedStationaryDensity (fun _ => b₀) ε (fun _ => 1) := by
  refine ⟨⟨?_, fun _ _ _ => rfl, fun x v => ?_, ?_⟩, ?_, ?_⟩
  · exact contDiff_maxwellian.comp (contDiff_snd.sub contDiff_const)
  · simp only [stationaryKFPOperator, localMaxwellian, divergence_maxwellian_drift,
      laplacian_maxwellian_shift]
    simp [divergence]
  · have hμ : (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
      rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ]
    rw [hμ]
    simp only [localMaxwellian]
    rw [integral_fun_snd (fun v : Vec n => maxwellian (v - b₀)),
      integral_sub_right_eq_self (μ := volume) maxwellian b₀, integral_maxwellian]
    simp [torusVolume, Measure.real, volume_unitCube]
  · have : centeredProfile (fun _ => b₀) (localMaxwellian fun _ => b₀) = fun _ => 1 := by
      funext p
      simp [centeredProfile, localMaxwellian, (maxwellian_pos p.2).ne']
    rw [this]
    exact memSM_one
  · refine ⟨contDiff_const, fun _ _ => rfl, fun x => ?_, ?_⟩
    · simp [stationaryCorrectedOperator, divergence, correctedDrift, acceleration]
    · simp [torusVolume, Measure.real, volume_unitCube]

end StationaryKFP
