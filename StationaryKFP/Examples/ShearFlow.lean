/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import Mathlib
public import StationaryKFP.Examples.ConstantFlow

/-!
# The shear-flow example

The shear flow `b(x) = sin(2π x_j) e_i` with `i ≠ j` is smooth, `ℤⁿ`-periodic, divergence-free and
not constant. For it, `u ≡ 1` is the corrected stationary density at every `ε`, the selected limit
is `u₀ ≡ 1` with gradient `0`, and `χ = 0` solves the transport corrector equation
(`shear_macroscopic_witness`). So the macroscopic hypotheses of `selected_stationary_limit` and
`rate_iff_transport_corrector` can hold for a non-constant flow. These lemmas were first proved
among the checks made when the definitions and statements were approved (2026-11-10).

This module imports all of Mathlib, so the root module `StationaryKFP` does not import it.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

theorem integral_fderiv_apply_eq_zero {φ : Vec n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Vec n) : ∫ x, fderiv ℝ φ x v = 0 := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcf : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Vec n)))
    (f := fun _ : Vec n => (1 : ℝ)) (g := φ) (v := v) ?_ ?_ ?_
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  · simpa using h
  · simp
  · simpa using hcf.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  · simpa using hφ.continuous.integrable_of_hasCompactSupport hc

theorem integral_gradient_eq_zero {φ : Vec n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ∫ x, ∇ φ x = 0 := by
  have hcont : Continuous (fun x => ∇ φ x) :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have hsupp : HasCompactSupport (fun x => ∇ φ x) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _)
  have hint : Integrable (fun x => ∇ φ x) := hcont.integrable_of_hasCompactSupport hsupp
  refine ext_inner_right ℝ fun e => ?_
  rw [inner_zero_left, real_inner_comm, ← integral_inner hint]
  have hx : ∀ x, ⟪e, ∇ φ x⟫ = fderiv ℝ φ x e := fun x => by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [hx]
  exact integral_fderiv_apply_eq_zero hφ hc e

theorem hasWeakGradient_const (c : ℝ) : HasWeakGradient (fun _ : Vec n => c) (fun _ => 0) := by
  intro φ hφ hc
  simp only [smul_zero, integral_zero, neg_zero]
  rw [integral_smul, integral_gradient_eq_zero hφ hc, smul_zero]

theorem isPeriodicH1With_const (c : ℝ) : IsPeriodicH1With (fun _ : Vec n => c) (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, memLp_const c, memLp_const 0, hasWeakGradient_const c⟩

/-- A shear flow `b(x) = sin(2π x_j) e_i`. -/
def shear (i j : Fin n) (x : Vec n) : Vec n :=
  Real.sin (2 * Real.pi * x j) • EuclideanSpace.single i (1 : ℝ)

theorem hasFDerivAt_shear (i j : Fin n) (x : Vec n) :
    HasFDerivAt (shear i j)
      ((Real.cos (2 * Real.pi * x j) • (2 * Real.pi) •
        (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ)).smulRight (EuclideanSpace.single i (1 : ℝ)))
      x := by
  have h1 : HasFDerivAt (fun x : Vec n => 2 * Real.pi * x j)
      ((2 * Real.pi) • (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ)) x := by
    simpa using ((EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).hasFDerivAt).const_mul (2 * Real.pi)
  exact ((Real.hasDerivAt_sin (2 * Real.pi * x j)).comp_hasFDerivAt x h1).smul_const
    (EuclideanSpace.single i (1 : ℝ))

theorem fderiv_shear_apply (i j : Fin n) (x v : Vec n) :
    fderiv ℝ (shear i j) x v =
      (Real.cos (2 * Real.pi * x j) * (2 * Real.pi * v j)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [(hasFDerivAt_shear i j x).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

theorem contDiff_shear (i j : Fin n) : ContDiff ℝ ∞ (shear i j) := by
  unfold shear
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).contDiff)).smul contDiff_const

theorem isPeriodic_shear (i j : Fin n) : IsPeriodic (shear i j) := by
  intro z x
  simp only [shear]
  congr 1
  have : (x + latticeVec z) j = x j + z j := by simp [latticeVec]
  rw [this, show 2 * Real.pi * (x j + (z j : ℝ)) = 2 * Real.pi * x j + (z j : ℤ) * (2 * Real.pi) by
    ring]
  exact Real.sin_add_int_mul_two_pi _ _

theorem divergence_shear {i j : Fin n} (hij : i ≠ j) (x : Vec n) :
    divergence (shear i j) x = 0 := by
  simp only [divergence, fderiv_shear_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simp [hij]
  · rw [PiLp.smul_apply]; simp [hk]

theorem acceleration_shear {i j : Fin n} (hij : i ≠ j) (x : Vec n) :
    acceleration (shear i j) x = 0 := by
  simp [acceleration, fderiv_shear_apply, shear, Ne.symm hij]

theorem shear_not_const (i j : Fin n) : ¬ ∃ b₀, ∀ x, shear i j x = b₀ := by
  rintro ⟨b₀, hb⟩
  have h := congrArg (fun v : Vec n => v i)
    ((hb 0).trans (hb (EuclideanSpace.single j (1 / 4 : ℝ))).symm)
  have hs : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [shear] at h
  rw [hs] at h
  norm_num at h

theorem isCorrectedStationaryDensity_shear {i j : Fin n} (hij : i ≠ j) (ε : ℝ) :
    IsCorrectedStationaryDensity (shear i j) ε (fun _ => 1) := by
  refine ⟨contDiff_const, fun _ _ => rfl, fun x => ?_, ?_⟩
  · have : (fun x' => (fun _ : Vec n => (1 : ℝ)) x' • correctedDrift (shear i j) ε x') =
        shear i j := by
      funext x'; simp [correctedDrift, acceleration_shear hij]
    rw [stationaryCorrectedOperator, this, divergence_shear hij, InnerProductSpace.laplacian_const]
    simp
  · simp [torusVolume, Measure.real, volume_unitCube]

theorem isSelectedLimit_shear {i j : Fin n} (hij : i ≠ j) :
    IsSelectedLimit (shear i j) (fun _ => 1) (fun _ => 0) := by
  refine ⟨⟨isPeriodicH1With_const 1, Eventually.of_forall fun x => by simp⟩, ?_,
    fun φ Dφ _ => ?_⟩
  · simp [torusVolume, Measure.real, volume_unitCube]
  · simp [acceleration_shear hij]

theorem transportCorrector_shear {i j : Fin n} (hij : i ≠ j) :
    IsPeriodicH1With (fun _ : Vec n => (0 : ℝ)) (fun _ => 0) ∧
      IsTransportCorrector (shear i j) (fun _ => 1) (fun _ => 0) (fun _ => 0) :=
  ⟨isPeriodicH1With_const 0, fun φ Dφ _ => by simp [acceleration_shear hij]⟩

/-- **Inhabitation witness for a non-constant flow.** The shear flow is smooth, periodic,
divergence-free and non-constant, and it satisfies the macroscopic hypotheses `hu₀` and `hu` of
`rate_iff_transport_corrector`, the family hypothesis of `selected_stationary_limit`, and the
corrector side of the equivalence in `rate_iff_transport_corrector`. -/
theorem shear_macroscopic_witness (hn : 2 ≤ n) :
    ∃ b : Vec n → Vec n, ContDiff ℝ ∞ b ∧ IsPeriodic b ∧ (∀ x, divergence b x = 0) ∧
      (¬ ∃ b₀, ∀ x, b x = b₀) ∧ IsSelectedLimit b (fun _ => 1) (fun _ => 0) ∧
      (∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε ((fun _ _ => (1 : ℝ)) ε)) ∧
      ∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b (fun _ => 1) (fun _ => 0) χ := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact ⟨shear _ _, contDiff_shear _ _, isPeriodic_shear _ _, divergence_shear hij,
    shear_not_const _ _, isSelectedLimit_shear hij,
    fun ε _ => isCorrectedStationaryDensity_shear hij ε, _, _, transportCorrector_shear hij⟩

end StationaryKFP
