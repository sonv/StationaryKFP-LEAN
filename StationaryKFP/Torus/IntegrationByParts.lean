/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integration by parts on the torus

For a `C¹` function `f` on `𝕋ⁿ = ℝⁿ/ℤⁿ`, i.e. a `ℤⁿ`-periodic function on `ℝⁿ`, every directional
derivative has mean zero: `∫_{𝕋ⁿ} ∂_v f dx = 0`, the integral being over the unit cube `(0,1)ⁿ`
(`torusVolume`). This is the integration by parts on the periodic `𝕋ⁿ`, without boundary terms,
behind graph node `lem:stationary-H3-estimate#drift-cancellation` of `main-ndim-projection.tex`
(commit `1f1676f`), l.3098–3127 (the cancellation itself is in
`StationaryKFP.Macroscopic.DriftCancellation`).

The proof transports the cube to the box `[0,1]ⁿ ⊆ Fin n → ℝ` and applies the divergence theorem
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` to the family
`fₖ = vₖ f`; periodicity makes the contributions of opposite faces cancel.
-/

public section

open MeasureTheory Set

namespace StationaryKFP

variable {n : ℕ}

/-- Expansion of `v ∈ ℝⁿ` in the standard basis. -/
private theorem sum_coord_smul_single (v : Vec n) :
    ∑ k, v k • EuclideanSpace.single k (1 : ℝ) = v := by
  ext i
  simp [Pi.single_apply]

/-- The `k`-th standard basis vector is the lattice vector of the `k`-th unit integer vector. -/
private theorem toLp_single_eq_latticeVec (k : Fin n) :
    (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : Vec n) = latticeVec (Pi.single k 1) := by
  ext j
  simp [latticeVec, Pi.single_apply]

/-- The front face `xₖ = 1` of the unit box is the back face `xₖ = 0` translated by `eₖ`. -/
private theorem insertNth_one_eq {m : ℕ} (k : Fin (m + 1)) (z : Fin m → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) k 1 z =
      Fin.insertNth (α := fun _ => ℝ) k 0 z + Pi.single k 1 := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨j, rfl⟩ <;> simp

/-- **Integration by parts on `𝕋ⁿ`.** For a `C¹` `ℤⁿ`-periodic `f`, the directional derivative
`∂_v f` has integral zero over the unit cube. This is the boundary-free integration by parts on the
periodic `𝕋ⁿ` used by graph node `lem:stationary-H3-estimate#drift-cancellation`
(`main-ndim-projection.tex`, l.3098–3120). -/
theorem integral_fderiv_eq_zero_of_isPeriodic {f : Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : IsPeriodic f) (v : Vec n) : ∫ x, fderiv ℝ f x v ∂torusVolume = 0 := by
  rcases n with _ | m
  · have hv : v = 0 := by ext i; exact i.elim0
    simp [hv]
  set L : (Fin (m + 1) → ℝ) →L[ℝ] Vec (m + 1) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).symm :
      (Fin (m + 1) → ℝ) →L[ℝ] Vec (m + 1))
  have hLapply : ∀ y, L y = WithLp.toLp 2 y := fun y => rfl
  -- Transport the integral over the cube to the box `[0,1]ⁿ` in `Fin n → ℝ`.
  have hA : ∫ x, fderiv ℝ f x v ∂torusVolume =
      ∫ y in Icc (0 : Fin (m + 1) → ℝ) 1, fderiv ℝ f (L y) v := by
    have h1 := (PiLp.volume_preserving_toLp (Fin (m + 1))).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x => fderiv ℝ f x v) unitCube
    have h2 : (WithLp.toLp 2 ⁻¹' (unitCube : Set (Vec (m + 1)))) =
        Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
      ext y; simp [unitCube]
    have h3 : (Set.pi univ fun _ => Ioo (0 : ℝ) 1) =ᵐ[volume] Icc (0 : Fin (m + 1) → ℝ) 1 := by
      have := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (m + 1) => (volume : Measure ℝ))
        (f := 0) (g := 1)
      rw [volume_pi]
      simpa only [Pi.zero_apply, Pi.one_apply] using this
    rw [h2, setIntegral_congr_set h3] at h1
    rw [← h1]
    rfl
  -- The divergence of the family `fₖ = vₖ f` is `∂_v f`.
  have hD : ∀ y, ∑ k, (v k • (fderiv ℝ f (L y)).comp L) (Pi.single k 1) =
      fderiv ℝ f (L y) v := by
    intro y
    conv_rhs => rw [← sum_coord_smul_single v]
    simp [map_sum, hLapply, PiLp.toLp_single]
  have hB := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (m + 1) → ℝ) 1
    zero_le_one (fun k y => v k * f (L y)) (fun k y => v k • (fderiv ℝ f (L y)).comp L) ∅
    countable_empty (fun k => (continuous_const.mul (hf.continuous.comp L.continuous)).continuousOn)
    (fun y _ k => HasFDerivAt.const_smul (HasFDerivAt.comp y
      (hf.differentiable one_ne_zero (L y)).hasFDerivAt L.hasFDerivAt) (v k)) ?_
  · rw [hA]
    simp only [hD] at hB
    rw [hB]
    -- Periodicity: the integrals over opposite faces agree.
    refine Finset.sum_eq_zero fun k _ => ?_
    have hface : ∀ z : Fin m → ℝ, f (L (Fin.insertNth (α := fun _ => ℝ) k 1 z)) =
        f (L (Fin.insertNth (α := fun _ => ℝ) k 0 z)) := by
      intro z
      rw [insertNth_one_eq, map_add, hLapply (Pi.single k 1), toLp_single_eq_latticeVec, hper]
    simp [hface]
  · simp only [hD]
    exact ((hf.continuous_fderiv one_ne_zero).comp L.continuous).clm_apply
      continuous_const |>.integrableOn_Icc

end StationaryKFP
