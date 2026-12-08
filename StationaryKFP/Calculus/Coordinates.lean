/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth calculus on `ℝⁿ` in coordinates

Coordinate formulas for the gradient, the Euclidean inner product and the Laplacian on
`Vec n = ℝⁿ` (the divergence is a coordinate sum by definition); the linearity and product rules
of the divergence; `Δu = ∇·∇u`;
periodicity of derivatives; and the smoothness of the acceleration `c = (D_x b) b` and of the
corrected drift `F = b − εc` of `main-ndim-projection.tex` (commit `1f1676f`, l.155–165).

These lemmas were private helpers of several modules (for example
`StationaryKFP.Macroscopic.StationaryFlux`), and `isPeriodic_gradient` was a public lemma of
`StationaryKFP.Examples.DefinitionChecks`. They form this public kit, which other modules import
instead of repeating them.

-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Coordinates -/

/-- The coordinates of the gradient are the partial derivatives. -/
theorem gradient_apply (w : Vec n → ℝ) (x : Vec n) (i : Fin n) :
    (∇ w x) i = fderiv ℝ w x (EuclideanSpace.single i 1) := by
  have h := EuclideanSpace.inner_single_left i (1 : ℝ) (∇ w x)
  rw [inner_gradient_right] at h
  simpa using h.symm

/-- The Euclidean inner product in coordinates. -/
theorem inner_eq_sum (a c : Vec n) : ⟪a, c⟫ = ∑ i, a i * c i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The Laplacian is the sum of the pure second partial derivatives. -/
theorem laplacian_eq_sum (w : Vec n → ℝ) (x : Vec n) :
    Δ w x = ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- The derivative of a coordinate of a vector field. -/
theorem hasFDerivAt_coord {F : Vec n → Vec n} {x : Vec n} {B : Vec n →L[ℝ] Vec n}
    (h : HasFDerivAt F B x) (i : Fin n) :
    HasFDerivAt (fun y => F y i) ((EuclideanSpace.proj i).comp B) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x h

/-- The derivative of the partial derivative `x ↦ ∂_v w(x)`. -/
theorem hasFDerivAt_fderiv_apply {w : Vec n → ℝ} {x : Vec n}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (v : Vec n) :
    HasFDerivAt (fun y => fderiv ℝ w y v) ((fderiv ℝ (fderiv ℝ w) x).flip v) x := by
  simpa using hw.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

/-- The coordinates of a Bochner integral with values in `ℝⁿ`. -/
theorem integral_apply_coord {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Vec n}
    (hf : Integrable f μ) (i : Fin n) : (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ :=
  ((EuclideanSpace.proj i).integral_comp_comm hf).symm

/-! ### Periodicity and smoothness of derivatives -/

/-- The derivative of a periodic function is periodic. -/
theorem isPeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Vec n → F} (hw : IsPeriodic w) : IsPeriodic (fderiv ℝ w) := by
  intro z x
  rw [← fderiv_comp_add_right]
  simp only [hw z]

/-- The gradient of a periodic function is periodic. -/
theorem isPeriodic_gradient {w : Vec n → ℝ} (hw : IsPeriodic w) : IsPeriodic (∇ w) := by
  intro z x
  simp only [gradient, isPeriodic_fderiv hw z x]

/-- The gradient of a `C¹` function is continuous. -/
theorem continuous_gradient {w : Vec n → ℝ} (hw : ContDiff ℝ 1 w) : Continuous (∇ w) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp (hw.continuous_fderiv one_ne_zero)

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_gradient {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (∇ u) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp (contDiff_infty_iff_fderiv.1 hu).2

/-- The acceleration `c = (D_x b) b` of a smooth flow is smooth. -/
theorem contDiff_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (acceleration b) :=
  (contDiff_infty_iff_fderiv.1 hb).2.clm_apply hb

/-- The corrected drift `F = b − εc` of a smooth flow is smooth. -/
theorem contDiff_correctedDrift {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ) :
    ContDiff ℝ ∞ (correctedDrift b ε) :=
  hb.sub ((contDiff_acceleration hb).const_smul ε)

/-! ### The divergence -/

/-- The divergence is additive: `∇·(F + G) = ∇·F + ∇·G`. -/
theorem divergence_add {F G : Vec n → Vec n} {x : Vec n} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y + G y) x = divergence F x + divergence G x := by
  simp only [divergence, fderiv_fun_add hF hG, add_apply, WithLp.ofLp_add,
    Pi.add_apply, Finset.sum_add_distrib]

/-- The divergence is linear: `∇·(F − cG) = ∇·F − c ∇·G`. -/
theorem divergence_sub_smul {F G : Vec n → Vec n} {x : Vec n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (c : ℝ) :
    divergence (fun y => F y - c • G y) x = divergence F x - c * divergence G x := by
  have h : fderiv ℝ (fun y => F y - c • G y) x = fderiv ℝ F x - c • fderiv ℝ G x :=
    (hF.hasFDerivAt.sub (hG.hasFDerivAt.const_smul c)).fderiv
  simp only [divergence, h, sub_apply, smul_apply,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- The product rule `∇·(f F) = F·∇f + f ∇·F`. -/
theorem divergence_smul {f : Vec n → ℝ} {F : Vec n → Vec n} {x : Vec n}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => f y • F y) x = ⟪F x, ∇ f x⟫ + f x * divergence F x := by
  simp only [divergence, fderiv_fun_smul hf hF, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum, inner_eq_sum, gradient_apply]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _) rfl

/-- `Δu = ∇·∇u` for smooth `u`. -/
theorem laplacian_eq_divergence_gradient {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (x : Vec n) :
    Δ u x = divergence (∇ u) x := by
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hu).2
  rw [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : (fun y => (∇ u y) j) = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) :=
    funext fun y => gradient_apply u y j
  have h1 := (hasFDerivAt_coord
    (((contDiff_gradient hu).differentiable (by simp)) x).hasFDerivAt j).fderiv
  have h2 := (hasFDerivAt_fderiv_apply ((hDu.differentiable (by simp)) x)
    (EuclideanSpace.single j 1)).fderiv
  rw [hcoord] at h1
  rw [h1] at h2
  have h3 := congrArg (fun L : Vec n →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h2
  simpa using h3.symm

end StationaryKFP
