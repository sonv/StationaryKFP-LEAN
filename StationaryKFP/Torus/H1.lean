/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The `H¹(𝕋ⁿ)` predicates

The predicate API of the Sobolev space `H¹(𝕋ⁿ)` of `main-ndim-projection.tex` (commit `1f1676f`),
which appears in the space of first integrals `𝓘_b` (l.424) and in the conventions "All Sobolev
spaces are on `𝕋ⁿ`" and `‖w‖²_{H¹} = ‖w‖²_{L²} + ‖∇ₓw‖²_{L²}` (l.648–652). Following ruling R3,
`H¹(𝕋ⁿ)` consists of the `ℤⁿ`-periodic functions that are square integrable on the cell and have a
periodic weak gradient on `ℝⁿ`; this is the frozen `IsPeriodicH1With` of `StationaryKFP.Defs`, built
on the weak gradient `HasWeakGradient`.

This module proves:
* a `C¹` function has its classical gradient as weak gradient, and a `C¹` periodic function is
  in `H¹(𝕋ⁿ)` with its classical gradient (`hasWeakGradient_gradient`,
  `isPeriodicH1With_gradient`); continuous functions are square integrable on `𝕋ⁿ`
  (`memLp_torus_of_continuous`);
* members of `H¹(𝕋ⁿ)` and their weak gradients are locally integrable on `ℝⁿ`;
* weak gradients and `H¹(𝕋ⁿ)` are closed under sums, differences, negation and constant
  multiples, and under almost-everywhere changes of the function and the gradient (on `ℝⁿ` for
  `HasWeakGradient`, on the cell for `IsPeriodicH1With`).

`HasWeakGradient` tests against smooth compactly supported functions on `ℝⁿ` with Bochner
integrals, which vanish for non-integrable integrands; the sum and difference rules for
`HasWeakGradient` therefore assume local integrability, which `H¹(𝕋ⁿ)` provides.

The smooth-function lemmas were first proved, for `C^∞` functions, in the checks made when the
definitions were approved (2026-11-10), in `StationaryKFP.Examples.DefinitionChecks`.
-/

public section

open MeasureTheory Set
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ### Smooth functions -/

/-- A continuous function on `ℝⁿ` is square integrable on `𝕋ⁿ` (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). -/
theorem memLp_torus_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Vec n → F}
    (hf : Continuous f) : MemLp f 2 torusVolume := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec n) n).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_unitCube fun x hx => hC x ?_)
  rw [mem_closedBall_zero_iff]
  exact norm_le_of_mem_cell (mem_cell.2 fun i => Ioo_subset_Ico_self (hx i))

/-- **The classical gradient is the weak gradient** (`main-ndim-projection.tex`
l.424 and l.648–652, read through ruling R3). For a `C¹` function `w` on `ℝⁿ`, `∇w` is the weak
gradient of `w`. -/
theorem hasWeakGradient_gradient {w : Vec n → ℝ} (hw : ContDiff ℝ 1 w) :
    HasWeakGradient w (∇ w) := by
  intro φ hφ hφc
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hgw : Continuous (∇ w) := continuous_gradient hw
  have hgφ : Continuous (∇ φ) := continuous_gradient hφ1
  have hfw : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
  have hfφ : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv one_ne_zero
  have hcs_gφ : HasCompactSupport (∇ φ) :=
    (hφc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _)
  have i1 : Integrable (fun x => w x • ∇ φ x) :=
    (hw.continuous.smul hgφ).integrable_of_hasCompactSupport (hcs_gφ.smul_left (f := w))
  have i2 : Integrable (fun x => φ x • ∇ w x) :=
    (hφ.continuous.smul hgw).integrable_of_hasCompactSupport (hφc.smul_right (f' := ∇ w))
  refine PiLp.ext fun i => ?_
  set v : Vec n := EuclideanSpace.single i 1
  have e1 : (∫ x, w x • ∇ φ x).ofLp i = ∫ x, w x * fderiv ℝ φ x v := by
    rw [integral_apply_coord i1 i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (w x • ∇ φ x) i = _
    rw [PiLp.smul_apply, gradient_apply, smul_eq_mul]
  have e2 : (-∫ x, φ x • ∇ w x).ofLp i = -∫ x, fderiv ℝ w x v * φ x := by
    rw [PiLp.neg_apply]
    congr 1
    rw [integral_apply_coord i2 i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (φ x • ∇ w x) i = _
    rw [PiLp.smul_apply, gradient_apply, smul_eq_mul, mul_comm]
  rw [e1, e2]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hw.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
  · exact ((hfw.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      (hφc.mul_left (f := fun x => fderiv ℝ w x v))
  · exact (hw.continuous.mul (hfφ.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply ℝ v).mul_left (f := w))
  · exact (hw.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      (hφc.mul_left (f := w))

/-- **`C¹` periodic functions are in `H¹(𝕋ⁿ)`** (`main-ndim-projection.tex` l.424
and l.648–652, read through ruling R3). A `C¹` `ℤⁿ`-periodic `w` belongs to `H¹(𝕋ⁿ)` with weak
gradient its classical gradient `∇w`. -/
theorem isPeriodicH1With_gradient {w : Vec n → ℝ} (hw : ContDiff ℝ 1 w) (hper : IsPeriodic w) :
    IsPeriodicH1With w (∇ w) :=
  ⟨hper, isPeriodic_gradient hper, memLp_torus_of_continuous hw.continuous,
    memLp_torus_of_continuous (continuous_gradient hw), hasWeakGradient_gradient hw⟩

/-! ### Local integrability -/

/-- A member of `H¹(𝕋ⁿ)` is locally integrable on `ℝⁿ` (`main-ndim-projection.tex`
l.424 and l.648–652, read through ruling R3). -/
theorem IsPeriodicH1With.locallyIntegrable {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (h : IsPeriodicH1With w Dw) : LocallyIntegrable w :=
  locallyIntegrable_of_isPeriodic h.1 (integrableOn_cell_of_memLp h.2.2.1)

/-- The weak gradient of a member of `H¹(𝕋ⁿ)` is locally integrable on `ℝⁿ`
(`main-ndim-projection.tex` l.424 and l.648–652, read through ruling R3). -/
theorem IsPeriodicH1With.locallyIntegrable_grad {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (h : IsPeriodicH1With w Dw) : LocallyIntegrable Dw :=
  locallyIntegrable_of_isPeriodic h.2.1 (integrableOn_cell_of_memLp h.2.2.2.1)

/-! ### Algebra of weak gradients -/

/-- A locally integrable function times the gradient of a test function is integrable. -/
private theorem integrable_smul_gradient_testFn {w : Vec n → ℝ} (hl : LocallyIntegrable w)
    {φ : Vec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable fun x => w x • ∇ φ x :=
  hl.integrable_smul_right_of_hasCompactSupport (continuous_gradient (hφ.of_le (by simp)))
    ((hφc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _))

/-- A test function times a locally integrable vector field is integrable. -/
private theorem integrable_testFn_smul {Dw : Vec n → Vec n} (hl : LocallyIntegrable Dw)
    {φ : Vec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable fun x => φ x • Dw x :=
  hl.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc

/-- **Sum rule for weak gradients** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). If `Dw` and `Dw'` are weak gradients of the locally
integrable `w` and `w'`, and are locally integrable, then `Dw + Dw'` is a weak gradient of
`w + w'`. -/
theorem HasWeakGradient.add {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (hw : HasWeakGradient w Dw) (hw' : HasWeakGradient w' Dw') (hl : LocallyIntegrable w)
    (hl' : LocallyIntegrable w') (hDl : LocallyIntegrable Dw) (hDl' : LocallyIntegrable Dw') :
    HasWeakGradient (fun x => w x + w' x) (fun x => Dw x + Dw' x) := by
  intro φ hφ hφc
  simp only [add_smul, smul_add]
  rw [integral_add (integrable_smul_gradient_testFn hl hφ hφc)
      (integrable_smul_gradient_testFn hl' hφ hφc),
    integral_add (integrable_testFn_smul hDl hφ hφc) (integrable_testFn_smul hDl' hφ hφc),
    hw φ hφ hφc, hw' φ hφ hφc, neg_add]

/-- **Constant multiples of weak gradients** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). If `Dw` is a weak gradient of `w`, then `c Dw` is a weak
gradient of `c w`. -/
theorem HasWeakGradient.const_mul {w : Vec n → ℝ} {Dw : Vec n → Vec n} (c : ℝ)
    (hw : HasWeakGradient w Dw) :
    HasWeakGradient (fun x => c * w x) (fun x => c • Dw x) := by
  intro φ hφ hφc
  simp only [mul_smul, smul_comm (φ _) c]
  rw [integral_smul, integral_smul, hw φ hφ hφc, smul_neg]

/-- **Negation of weak gradients** (`main-ndim-projection.tex` l.424 and l.648–652,
read through ruling R3). If `Dw` is a weak gradient of `w`, then `-Dw` is a weak gradient of
`-w`. -/
theorem HasWeakGradient.neg {w : Vec n → ℝ} {Dw : Vec n → Vec n} (hw : HasWeakGradient w Dw) :
    HasWeakGradient (fun x => -w x) (fun x => -Dw x) := by
  intro φ hφ hφc
  simp only [neg_smul, smul_neg, integral_neg, hw φ hφ hφc]

/-- **Difference rule for weak gradients** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). If `Dw` and `Dw'` are weak gradients of the locally
integrable `w` and `w'`, and are locally integrable, then `Dw - Dw'` is a weak gradient of
`w - w'`. -/
theorem HasWeakGradient.sub {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (hw : HasWeakGradient w Dw) (hw' : HasWeakGradient w' Dw') (hl : LocallyIntegrable w)
    (hl' : LocallyIntegrable w') (hDl : LocallyIntegrable Dw) (hDl' : LocallyIntegrable Dw') :
    HasWeakGradient (fun x => w x - w' x) (fun x => Dw x - Dw' x) := by
  intro φ hφ hφc
  simp only [sub_smul, smul_sub]
  rw [integral_sub (integrable_smul_gradient_testFn hl hφ hφc)
      (integrable_smul_gradient_testFn hl' hφ hφc),
    integral_sub (integrable_testFn_smul hDl hφ hφc) (integrable_testFn_smul hDl' hφ hφc),
    hw φ hφ hφc, hw' φ hφ hφc, neg_sub_neg, neg_sub]

/-- **Weak gradients are almost-everywhere classes** (`main-ndim-projection.tex`
l.424 and l.648–652, read through ruling R3). Changing `w` and `Dw` on Lebesgue-null subsets of
`ℝⁿ` preserves the weak gradient relation. -/
theorem HasWeakGradient.congr_ae {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (hw : HasWeakGradient w Dw) (h : w =ᵐ[volume] w') (hD : Dw =ᵐ[volume] Dw') :
    HasWeakGradient w' Dw' := by
  intro φ hφ hφc
  have e1 : ∫ x, w' x • ∇ φ x = ∫ x, w x • ∇ φ x :=
    integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  have e2 : ∫ x, φ x • Dw' x = ∫ x, φ x • Dw x :=
    integral_congr_ae (by filter_upwards [hD] with x hx; rw [hx])
  rw [e1, e2]
  exact hw φ hφ hφc

/-! ### Algebra of `H¹(𝕋ⁿ)` -/

/-- **`H¹(𝕋ⁿ)` is closed under sums** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). -/
theorem IsPeriodicH1With.add {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (h : IsPeriodicH1With w Dw) (h' : IsPeriodicH1With w' Dw') :
    IsPeriodicH1With (fun x => w x + w' x) (fun x => Dw x + Dw' x) :=
  ⟨fun z x => by simp only [h.1 z x, h'.1 z x], fun z x => by simp only [h.2.1 z x, h'.2.1 z x],
    h.2.2.1.add h'.2.2.1, h.2.2.2.1.add h'.2.2.2.1,
    h.2.2.2.2.add h'.2.2.2.2 h.locallyIntegrable h'.locallyIntegrable h.locallyIntegrable_grad
      h'.locallyIntegrable_grad⟩

/-- **`H¹(𝕋ⁿ)` is closed under constant multiples** (`main-ndim-projection.tex`
l.424 and l.648–652, read through ruling R3). -/
theorem IsPeriodicH1With.const_mul {w : Vec n → ℝ} {Dw : Vec n → Vec n} (c : ℝ)
    (h : IsPeriodicH1With w Dw) :
    IsPeriodicH1With (fun x => c * w x) (fun x => c • Dw x) :=
  ⟨fun z x => by simp only [h.1 z x], fun z x => by simp only [h.2.1 z x],
    h.2.2.1.const_mul c, h.2.2.2.1.const_smul c, h.2.2.2.2.const_mul c⟩

/-- **`H¹(𝕋ⁿ)` is closed under negation** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). -/
theorem IsPeriodicH1With.neg {w : Vec n → ℝ} {Dw : Vec n → Vec n} (h : IsPeriodicH1With w Dw) :
    IsPeriodicH1With (fun x => -w x) (fun x => -Dw x) :=
  ⟨fun z x => by simp only [h.1 z x], fun z x => by simp only [h.2.1 z x],
    h.2.2.1.neg, h.2.2.2.1.neg, h.2.2.2.2.neg⟩

/-- **`H¹(𝕋ⁿ)` is closed under differences** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). -/
theorem IsPeriodicH1With.sub {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (h : IsPeriodicH1With w Dw) (h' : IsPeriodicH1With w' Dw') :
    IsPeriodicH1With (fun x => w x - w' x) (fun x => Dw x - Dw' x) :=
  ⟨fun z x => by simp only [h.1 z x, h'.1 z x], fun z x => by simp only [h.2.1 z x, h'.2.1 z x],
    h.2.2.1.sub h'.2.2.1, h.2.2.2.1.sub h'.2.2.2.1,
    h.2.2.2.2.sub h'.2.2.2.2 h.locallyIntegrable h'.locallyIntegrable h.locallyIntegrable_grad
      h'.locallyIntegrable_grad⟩

/-- **`H¹(𝕋ⁿ)` consists of almost-everywhere classes on `𝕋ⁿ`** (`main-ndim-projection.tex` l.424 and
l.648–652, read through ruling R3). A periodic `w'` and a periodic `Dw'` that agree almost
everywhere on the cell with `w ∈ H¹(𝕋ⁿ)` and its weak gradient `Dw` form again a member of `H¹(𝕋ⁿ)`
with its weak gradient. -/
theorem IsPeriodicH1With.congr_ae {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (h : IsPeriodicH1With w Dw) (hw' : IsPeriodic w') (hDw' : IsPeriodic Dw')
    (e : w' =ᵐ[torusVolume] w) (eD : Dw' =ᵐ[torusVolume] Dw) :
    IsPeriodicH1With w' Dw' := by
  obtain ⟨hp, hDp, hL, hDL, hweak⟩ := h
  refine ⟨hw', hDw', hL.ae_eq e.symm, hDL.ae_eq eD.symm, hweak.congr_ae ?_ ?_⟩
  · exact ae_of_ae_torusVolume (P := fun x => w x = w' x)
      (fun z x => by simp only [hp z x, hw' z x]) e.symm
  · exact ae_of_ae_torusVolume (P := fun x => Dw x = Dw' x)
      (fun z x => by simp only [hDp z x, hDw' z x]) eD.symm

end StationaryKFP
