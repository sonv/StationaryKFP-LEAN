/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Kinetic.HPCorrespondence
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Torus.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Hairer–Pavliotis hypothesis for constant flows

For every constant flow `b ≡ b₀` and every `ε > 0`, the hypothesis of the frozen conditional anchor
`exists_isKineticStationaryDensity_of_hpDensity` holds (`exists_hpDensity_const`), so that
hypothesis is not vacuous. The proof is the reverse direction of the converse lemma at the local
Maxwellian `M(v − b₀)`, whose Gaussian-weighted bounds hold for every `ν < 1`
(`exists_bound_exp_mul_localMaxwellian_const`). That the local Maxwellian is a normalized
stationary kinetic density is proved as in `constant_flow_witness`
(`StationaryKFP.Examples.ConstantFlow`), whose module this one does not import.

This shows that the hypothesis is consistent, not that it holds for any non-constant flow: that is
the content of the theorem of Hairer and Pavliotis, the one unchecked input of ruling R8.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace Nat

namespace StationaryKFP

variable {n : ℕ}

/-- `(1 + t)^m e^{-a t² + β t} ≤ m! e^{1 + (β + 1)²/(4a)}` for `t ≥ 0` and `a > 0`. -/
private theorem one_add_pow_mul_exp_quadratic_le (m : ℕ) {a : ℝ} (ha : 0 < a) (β : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    (1 + t) ^ m * Real.exp (-a * t ^ 2 + β * t) ≤
      m ! * Real.exp (1 + (β + 1) ^ 2 / (4 * a)) := by
  have h1 : (1 + t) ^ m ≤ m ! * Real.exp (1 + t) := by
    have h := Real.pow_div_factorial_le_exp (1 + t) (by positivity) m
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  have h2 : 1 + t + (-a * t ^ 2 + β * t) ≤ 1 + (β + 1) ^ 2 / (4 * a) := by
    have h3 : (β + 1) * t - a * t ^ 2 ≤ (β + 1) ^ 2 / (4 * a) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (β + 1 - 2 * a * t)]
    linarith
  calc (1 + t) ^ m * Real.exp (-a * t ^ 2 + β * t)
      ≤ m ! * Real.exp (1 + t) * Real.exp (-a * t ^ 2 + β * t) := by gcongr
    _ = m ! * Real.exp (1 + t + (-a * t ^ 2 + β * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ m ! * Real.exp (1 + (β + 1) ^ 2 / (4 * a)) := by gcongr

/-- The derivatives of `e^h` for `h` of temperate growth:
`‖D^k e^h (x)‖ ≤ k! e^{h(x)} (C (1 + ‖x‖)^m)^k`. -/
private theorem exists_norm_iteratedFDeriv_exp_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} (hh : h.HasTemperateGrowth) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ k (fun y => Real.exp (h y)) x‖ ≤
        k ! * Real.exp (h x) * (C * (1 + ‖x‖) ^ m) ^ k := by
  obtain ⟨m, C, hC0, hC⟩ := hh.norm_iteratedFDeriv_le_uniform k
  refine ⟨m, 1 + C, by positivity, fun x => ?_⟩
  have hD : 1 ≤ (1 + C) * (1 + ‖x‖) ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg x]))
  refine norm_iteratedFDeriv_comp_le (g := Real.exp) Real.contDiff_exp hh.1 (mod_cast le_top) x
    (fun i _ => ?_) (fun i hi hik => ?_)
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · calc ‖iteratedFDeriv ℝ i h x‖ ≤ C * (1 + ‖x‖) ^ m := hC i hik x
      _ ≤ (1 + C) * (1 + ‖x‖) ^ m := by gcongr; linarith
      _ ≤ ((1 + C) * (1 + ‖x‖) ^ m) ^ i := le_self_pow₀ hD (by omega)

/-- **The Gaussian weighted bounds of the local Maxwellian of a constant flow.** For `ν < 1`, every
derivative of `e^{ν|v|²/2} M(v − b₀)` is bounded by `C (1 + |v|)^{-N}`. -/
theorem exists_bound_exp_mul_localMaxwellian_const (b₀ : Vec n) {ν : ℝ} (hν : ν < 1)
    (k N : ℕ) : ∃ C : ℝ, ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
      ‖iteratedFDeriv ℝ k
        (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * localMaxwellian (fun _ => b₀) q) p‖ ≤ C := by
  have hK : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  obtain ⟨h, hh_def⟩ : ∃ h : Vec n → ℝ, h = fun v => Real.log ((2 * Real.pi) ^ (-(n : ℝ) / 2))
      - ‖b₀‖ ^ 2 / 2 + ((ν - 1) / 2 * ‖v‖ ^ 2 + ⟪v, b₀⟫) := ⟨_, rfl⟩
  have hh : h.HasTemperateGrowth := by
    rw [hh_def]
    fun_prop
  -- the function is `e^h` of the velocity
  have hfun : (fun q : Vec n × Vec n => Real.exp (ν * ‖q.2‖ ^ 2 / 2) *
      localMaxwellian (fun _ => b₀) q) =
      (fun v => Real.exp (h v)) ∘ ContinuousLinearMap.snd ℝ (Vec n) (Vec n) := by
    funext q
    have e : Real.log ((2 * Real.pi) ^ (-(n : ℝ) / 2)) - ‖b₀‖ ^ 2 / 2
        + ((ν - 1) / 2 * ‖q.2‖ ^ 2 + ⟪q.2, b₀⟫) = Real.log ((2 * Real.pi) ^ (-(n : ℝ) / 2))
        + (ν * ‖q.2‖ ^ 2 / 2 + -‖q.2 - b₀‖ ^ 2 / 2) := by
      rw [norm_sub_sq_real]
      ring
    simp only [Function.comp_apply, ContinuousLinearMap.coe_snd', hh_def, localMaxwellian,
      maxwellian]
    rw [e, Real.exp_add, Real.exp_add, Real.exp_log hK]
    ring
  obtain ⟨m, C, hC0, hC⟩ := exists_norm_iteratedFDeriv_exp_comp_le hh k
  have hkC : 0 ≤ (k ! : ℝ) * C ^ k := mul_nonneg (by positivity) (pow_nonneg hC0 k)
  have ha : 0 < (1 - ν) / 2 := by linarith
  refine ⟨k ! * C ^ k * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    ((N + m * k) ! * Real.exp (1 + (‖b₀‖ + 1) ^ 2 / (4 * ((1 - ν) / 2)))), fun p => ?_⟩
  -- a function of the velocity alone has the velocity's derivatives
  have hsnd : ‖iteratedFDeriv ℝ k ((fun v => Real.exp (h v)) ∘
      ContinuousLinearMap.snd ℝ (Vec n) (Vec n)) p‖ ≤
      ‖iteratedFDeriv ℝ k (fun v => Real.exp (h v)) p.2‖ := by
    rw [(ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).iteratedFDeriv_comp_right
      hh.1.exp p (mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_snd_le ℝ (Vec n) (Vec n))
  -- the exponent is at most `log K - a |v|² + |b₀| |v|`, `a = (1 - ν)/2`
  have hexp : Real.exp (h p.2) ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.exp (-((1 - ν) / 2) * ‖p.2‖ ^ 2 + ‖b₀‖ * ‖p.2‖) := by
    rw [← Real.exp_log hK, ← Real.exp_add]
    gcongr
    have h1 := real_inner_le_norm p.2 b₀
    have h2 := sq_nonneg ‖b₀‖
    simp only [hh_def]
    linarith
  have hscal := one_add_pow_mul_exp_quadratic_le (N + m * k) ha ‖b₀‖ (norm_nonneg p.2)
  calc (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k
        (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * localMaxwellian (fun _ => b₀) q) p‖
      ≤ (1 + ‖p.2‖) ^ N * (k ! * Real.exp (h p.2) * (C * (1 + ‖p.2‖) ^ m) ^ k) := by
        rw [hfun]
        gcongr
        exact hsnd.trans (hC p.2)
    _ = k ! * C ^ k * ((1 + ‖p.2‖) ^ (N + m * k) * Real.exp (h p.2)) := by
        rw [pow_add, pow_mul]
        ring
    _ ≤ k ! * C ^ k * ((1 + ‖p.2‖) ^ (N + m * k) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 - ν) / 2) * ‖p.2‖ ^ 2 + ‖b₀‖ * ‖p.2‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hkC
    _ = k ! * C ^ k * (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((1 + ‖p.2‖) ^ (N + m * k) *
          Real.exp (-((1 - ν) / 2) * ‖p.2‖ ^ 2 + ‖b₀‖ * ‖p.2‖)) := by
        ring
    _ ≤ k ! * C ^ k * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ((N + m * k) ! * Real.exp (1 + (‖b₀‖ + 1) ^ 2 / (4 * ((1 - ν) / 2)))) :=
        mul_le_mul_of_nonneg_left hscal (mul_nonneg hkC hK.le)

/-- The local Maxwellian of a constant flow is a normalized stationary kinetic density, for every
real `ε`: it annihilates the velocity part of the operator, whatever its coefficient (copied from
`constant_flow_witness` of `StationaryKFP.Examples.ConstantFlow`). -/
theorem isKineticStationaryDensity_localMaxwellian_const (b₀ : Vec n) (ε : ℝ) :
    IsKineticStationaryDensity (fun _ => b₀) ε (localMaxwellian fun _ => b₀) := by
  refine ⟨?_, fun _ _ _ => rfl, fun x v => ?_, ?_⟩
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

/-- **Non-vacuity.** For every constant flow `b ≡ b₀` and every `ε > 0`, the hypothesis of the
conditional anchor holds (with `b x` written `b₀`): it is the reverse direction of the
converse lemma at the local Maxwellian. -/
theorem exists_hpDensity_const (b₀ : Vec n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρHP : Vec n × Vec n → ℝ, ContDiff ℝ ∞ ρHP ∧ IsPeriodicInPosition ρHP ∧
      (∀ x ξ : Vec n,
        (Real.sqrt ε)⁻¹ * (-divergence (fun x' => ρHP (x', ξ) • ξ) x
            - divergence (fun ξ' => ρHP (x, ξ') • b₀) ξ)
          + ε⁻¹ * (divergence (fun ξ' => ρHP (x, ξ') • ξ') ξ
            + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => ρHP (x, ξ')) ξ) = 0) ∧
      ∫ p, ρHP p ∂phaseVolume = 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 2 / Real.sqrt (2 * ε) ^ 2 → ∀ k N : ℕ, ∃ C : ℝ,
        ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
          ‖iteratedFDeriv ℝ k (fun q => Real.exp (δ * ‖q.2‖ ^ 2 / 2) * ρHP q) p‖ ≤ C :=
  (hpDensity_iff_exists_gaussianWeighted_of_pos (fun _ => b₀) hε).2
    ⟨localMaxwellian fun _ => b₀, isKineticStationaryDensity_localMaxwellian_const b₀ ε,
      fun _ _ hν k N => exists_bound_exp_mul_localMaxwellian_const b₀ hν k N⟩

/-- The same through the library form of the converse lemma, for `n ≥ 2`:
its standing hypotheses hold for a constant flow. -/
theorem exists_hpDensity_const_of_two_le (hn : 2 ≤ n) (b₀ : Vec n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρHP : Vec n × Vec n → ℝ, ContDiff ℝ ∞ ρHP ∧ IsPeriodicInPosition ρHP ∧
      (∀ x ξ : Vec n,
        (Real.sqrt ε)⁻¹ * (-divergence (fun x' => ρHP (x', ξ) • ξ) x
            - divergence (fun ξ' => ρHP (x, ξ') • b₀) ξ)
          + ε⁻¹ * (divergence (fun ξ' => ρHP (x, ξ') • ξ') ξ
            + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => ρHP (x, ξ')) ξ) = 0) ∧
      ∫ p, ρHP p ∂phaseVolume = 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 2 / Real.sqrt (2 * ε) ^ 2 → ∀ k N : ℕ, ∃ C : ℝ,
        ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
          ‖iteratedFDeriv ℝ k (fun q => Real.exp (δ * ‖q.2‖ ^ 2 / 2) * ρHP q) p‖ ≤ C :=
  (hpDensity_iff_exists_gaussianWeighted hn (fun _ => b₀) contDiff_const (fun _ _ => rfl)
      (fun _ => by simp [divergence]) ε hε).2
    ⟨localMaxwellian fun _ => b₀, isKineticStationaryDensity_localMaxwellian_const b₀ ε,
      fun _ _ hν k N => exists_bound_exp_mul_localMaxwellian_const b₀ hν k N⟩

end StationaryKFP
