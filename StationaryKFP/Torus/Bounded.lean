/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounded periodic functions

A continuous `ℤⁿ`-periodic function on `ℝⁿ` is bounded, because it takes all its values on the
compact closed unit cube `[0,1]ⁿ`. Every derivative of a smooth periodic function is periodic, so
it is bounded too. In particular the flow `b`, its Jacobian `D_x b` and its acceleration
`c = (D_x b) b` are bounded when `b` is smooth and periodic, and their `L^∞(𝕋ⁿ)` norms are finite.
These norms appear in `eq:rate-operator-bounds` (`C_G = 1 + ‖c‖_{L^∞}`) and in the bound of
`lem:corrector-coercivity` (`main-ndim-projection.tex`, commit `1f1676f`, l.673–680 and
l.1489–1490).

This is shared infrastructure, not a graph node.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- A continuous `ℤⁿ`-periodic function on `ℝⁿ` is bounded: it takes all its values on the
compact closed unit cube `[0,1]ⁿ`. -/
theorem IsPeriodic.exists_norm_le {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hper : IsPeriodic g) (hg : Continuous g) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  have hK : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [← hper (fun i => -⌊x i⌋) x]
  refine hC _ ⟨WithLp.ofLp (x + latticeVec fun i => -⌊x i⌋), mem_univ_pi.2 fun i => ?_,
    WithLp.toLp_ofLp _ _⟩
  have h : WithLp.ofLp (x + latticeVec fun i => -⌊x i⌋) i = Int.fract (x i) := by
    simp [latticeVec, Int.fract, sub_eq_add_neg]
  rw [h]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The derivative of a `ℤⁿ`-periodic function is `ℤⁿ`-periodic. -/
theorem IsPeriodic.isPeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec n → F} (hper : IsPeriodic f) : IsPeriodic (fderiv ℝ f) := fun z x => by
  rw [← fderiv_comp_add_right, show (fun w => f (w + latticeVec z)) = f from funext (hper z)]

/-- Every iterated derivative of a `ℤⁿ`-periodic function is `ℤⁿ`-periodic. -/
theorem IsPeriodic.isPeriodic_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec n → F} (hper : IsPeriodic f) (k : ℕ) : IsPeriodic (iteratedFDeriv ℝ k f) :=
  fun z x => by
    rw [← iteratedFDeriv_comp_add_right,
      show (fun w => f (w + latticeVec z)) = f from funext (hper z)]

/-- Every iterated derivative of a smooth `ℤⁿ`-periodic function is bounded. -/
theorem IsPeriodic.exists_norm_iteratedFDeriv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec n → F} (hper : IsPeriodic f) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hper.isPeriodic_iteratedFDeriv k).exists_norm_le
    (hf.continuous_iteratedFDeriv (mod_cast le_top))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The acceleration `c = (D_x b) b` of a `ℤⁿ`-periodic flow is `ℤⁿ`-periodic. -/
theorem IsPeriodic.isPeriodic_acceleration {b : Vec n → Vec n} (hper : IsPeriodic b) :
    IsPeriodic (acceleration b) := fun z x => by
  simp only [acceleration, hper.isPeriodic_fderiv z x, hper z x]

/-- The acceleration `c = (D_x b) b` of a `C¹` flow is continuous. -/
theorem continuous_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b) :
    Continuous (acceleration b) :=
  (hb.continuous_fderiv one_ne_zero).clm_apply hb.continuous

/-- A continuous `ℤⁿ`-periodic function belongs to `L^∞(𝕋ⁿ)`; in particular its `L^∞(𝕋ⁿ)` norm
`eLpNorm g ⊤ torusVolume` is finite. -/
theorem IsPeriodic.memLp_top {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hper : IsPeriodic g) (hg : Continuous g) : MemLp g ⊤ torusVolume := by
  obtain ⟨C, hC⟩ := hper.exists_norm_le hg
  exact memLp_top_of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

end StationaryKFP
