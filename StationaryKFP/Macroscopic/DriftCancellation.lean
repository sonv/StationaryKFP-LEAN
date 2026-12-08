/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Torus.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The divergence-free drift cancellation

Graph node `lem:stationary-H3-estimate#drift-cancellation` of `main-ndim-projection.tex` (commit
`1f1676f`): for a smooth, divergence-free, `ℤⁿ`-periodic `b` and every smooth `ℤⁿ`-periodic `w`,
`∫_{𝕋ⁿ} b·∇w Δw dx = −∫_{𝕋ⁿ} (∂ⱼbᵢ)(∂ᵢw)(∂ⱼw) dx`. Step 1 of the proof of
`lem:stationary-H3-estimate` states it for `w = u` (l.3039–3044) and Step 2 proves it for
`w = ∂_{x_k}u` (l.3098–3127). Hence `|∫_{𝕋ⁿ} b·∇w Δw dx| ≤ C_b ‖∇w‖²_{L²}` with `C_b` depending only
on `b`, the first inequality of `eq:H3-drift-bound` (l.3129–3134). The conventions are those of
l.637–643: `b` is smooth and divergence-free, `|𝕋ⁿ| = 1`, and `C_b` depends only on `n` and `b`.

The proof integrates by parts with `integral_fderiv_eq_zero_of_isPeriodic`, applied to the periodic
functions `bᵢ ∂ᵢw ∂ⱼw` in the direction `eⱼ` and `bᵢ (∂ⱼw)²` in the direction `eᵢ`. The symmetry of
the Hessian of `w` and `∇·b = 0` cancel the remaining terms. The bound takes
`C_b = n² sup_{[0,1]ⁿ} ‖D_x b‖`.
-/

public section

open MeasureTheory Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- The closed unit cube `[0,1]ⁿ` is compact. -/
private theorem isCompact_closedCube : IsCompact {x : Vec n | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  have h : {x : Vec n | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def, forall_and]
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The open unit cube lies in the closed one. -/
private theorem unitCube_subset_closedCube :
    (unitCube : Set (Vec n)) ⊆ {x : Vec n | ∀ i, x i ∈ Icc (0 : ℝ) 1} :=
  fun _ hx i => Ioo_subset_Icc_self (hx i)

/-- A continuous function is integrable on `𝕋ⁿ`. -/
private theorem integrable_torusVolume_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume :=
  (hg.continuousOn.integrableOn_compact isCompact_closedCube).mono_set unitCube_subset_closedCube

/-- The derivative of a periodic function is periodic. -/
private theorem isPeriodic_fderiv {w : Vec n → ℝ} (hw : IsPeriodic w) :
    IsPeriodic (fderiv ℝ w) := by
  intro z x
  rw [← fderiv_comp_add_right]
  simp only [hw z]

/-- The coordinates of the gradient are the partial derivatives. -/
private theorem gradient_apply (w : Vec n → ℝ) (x : Vec n) (i : Fin n) :
    (∇ w x) i = fderiv ℝ w x (EuclideanSpace.single i 1) := by
  have h := EuclideanSpace.inner_single_left i (1 : ℝ) (∇ w x)
  rw [inner_gradient_right] at h
  simpa using h.symm

/-- The Euclidean inner product in coordinates. -/
private theorem inner_eq_sum (a c : Vec n) : ⟪a, c⟫ = ∑ i, a i * c i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The Laplacian is the sum of the pure second partial derivatives. -/
private theorem laplacian_eq_sum (w : Vec n → ℝ) (x : Vec n) :
    Δ w x = ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- The derivative of a coordinate of a vector field. -/
private theorem hasFDerivAt_coord {b : Vec n → Vec n} {x : Vec n} {B : Vec n →L[ℝ] Vec n}
    (h : HasFDerivAt b B x) (i : Fin n) :
    HasFDerivAt (fun y => b y i) ((EuclideanSpace.proj i).comp B) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x h

/-- The derivative of the partial derivative `x ↦ ∂_u w(x)`. -/
private theorem hasFDerivAt_fderiv_apply {w : Vec n → ℝ} {x : Vec n}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (u : Vec n) :
    HasFDerivAt (fun y => fderiv ℝ w y u) ((fderiv ℝ (fderiv ℝ w) x).flip u) x := by
  simpa using hw.hasFDerivAt.clm_apply (hasFDerivAt_const u x)

/-- The product rule for `bᵢ ∂ₖw ∂ₗw`. -/
private theorem fderiv_coord_mul_fderiv_mul_fderiv {b : Vec n → Vec n} {w : Vec n → ℝ}
    {x : Vec n} (hb : DifferentiableAt ℝ b x) (hw : DifferentiableAt ℝ (fderiv ℝ w) x)
    (i k l : Fin n) (u : Vec n) :
    fderiv ℝ (fun y => b y i * (fderiv ℝ w y (EuclideanSpace.single k 1) *
        fderiv ℝ w y (EuclideanSpace.single l 1))) x u =
      fderiv ℝ b x u i * (fderiv ℝ w x (EuclideanSpace.single k 1) *
          fderiv ℝ w x (EuclideanSpace.single l 1)) +
        b x i * (fderiv ℝ (fderiv ℝ w) x u (EuclideanSpace.single k 1) *
            fderiv ℝ w x (EuclideanSpace.single l 1) +
          fderiv ℝ w x (EuclideanSpace.single k 1) *
            fderiv ℝ (fderiv ℝ w) x u (EuclideanSpace.single l 1)) := by
  have h := (hasFDerivAt_coord hb.hasFDerivAt i).fun_mul
    ((hasFDerivAt_fderiv_apply hw (EuclideanSpace.single k 1)).fun_mul
      (hasFDerivAt_fderiv_apply hw (EuclideanSpace.single l 1)))
  rw [h.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    PiLp.proj_apply]
  ring

/-- A double sum of continuous functions with zero integrals has zero integral. -/
private theorem integral_sum_sum_eq_zero {F : Fin n → Fin n → Vec n → ℝ}
    (hc : ∀ i j, Continuous (F i j)) (h0 : ∀ i j, ∫ x, F i j x ∂torusVolume = 0) :
    ∫ x, ∑ i, ∑ j, F i j x ∂torusVolume = 0 := by
  rw [integral_finsetSum _ fun i _ => integrable_torusVolume_of_continuous
    (continuous_finsetSum _ fun j _ => hc i j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_torusVolume_of_continuous (hc i j)]
  exact Finset.sum_eq_zero fun j _ => h0 i j

/-- **The divergence-free cancellation** (graph node
`lem:stationary-H3-estimate#drift-cancellation`, `main-ndim-projection.tex` l.3039–3044, proved at
l.3098–3127): for smooth `ℤⁿ`-periodic `b` with `∇·b = 0` and smooth `ℤⁿ`-periodic `w`,
`∫_{𝕋ⁿ} b·∇w Δw dx = −∫_{𝕋ⁿ} (∂ⱼbᵢ)(∂ᵢw)(∂ⱼw) dx`. -/
theorem integral_inner_gradient_mul_laplacian {b : Vec n → Vec n} {w : Vec n → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    (hw : ContDiff ℝ ∞ w) (hw_per : IsPeriodic w) :
    ∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume =
      -∫ x, ∑ i, ∑ j, jacobianEntry b x i j * (∇ w x) i * (∇ w x) j ∂torusVolume := by
  have hb1 : ContDiff ℝ 1 b := contDiff_infty.1 hb 1
  have hw2 : ContDiff ℝ 2 w := contDiff_infty.1 hw 2
  have hDw : ContDiff ℝ 1 (fderiv ℝ w) := hw2.fderiv_right (by norm_num)
  -- `R i k l = bᵢ ∂ₖw ∂ₗw` is periodic, so `∂_u R i k l` has integral zero.
  set R : Fin n → Fin n → Fin n → Vec n → ℝ := fun i k l y =>
    b y i * (fderiv ℝ w y (EuclideanSpace.single k 1) *
      fderiv ℝ w y (EuclideanSpace.single l 1)) with hR
  have hR_cd : ∀ i k l, ContDiff ℝ 1 (R i k l) := fun i k l =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hb1).mul
      ((hDw.clm_apply contDiff_const).mul (hDw.clm_apply contDiff_const))
  have hR_per : ∀ i k l, IsPeriodic (R i k l) := fun i k l z y => by
    simp only [hR, hb_per z y, isPeriodic_fderiv hw_per z y]
  have hR_int : ∀ i k l u, ∫ x, fderiv ℝ (R i k l) x u ∂torusVolume = 0 := fun i k l u =>
    integral_fderiv_eq_zero_of_isPeriodic (hR_cd i k l) (hR_per i k l) u
  have hR_cont : ∀ i k l u, Continuous fun x => fderiv ℝ (R i k l) x u := fun i k l u =>
    ((hR_cd i k l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- Pointwise, `b·∇w Δw = ∑ᵢⱼ ∂ⱼ(bᵢ ∂ᵢw ∂ⱼw) − ½ ∑ᵢⱼ ∂ᵢ(bᵢ (∂ⱼw)²) − ∑ᵢⱼ (∂ⱼbᵢ) ∂ᵢw ∂ⱼw`.
  have hpt : ∀ x, ⟪b x, ∇ w x⟫ * Δ w x =
      (∑ i, ∑ j, fderiv ℝ (R i i j) x (EuclideanSpace.single j 1)
        - (1 / 2) * ∑ i, ∑ j, fderiv ℝ (R i j j) x (EuclideanSpace.single i 1))
      - ∑ i, ∑ j, jacobianEntry b x i j * (∇ w x) i * (∇ w x) j := by
    intro x
    have hbx : DifferentiableAt ℝ b x := hb1.differentiable one_ne_zero x
    have hwx : DifferentiableAt ℝ (fderiv ℝ w) x := hDw.differentiable one_ne_zero x
    have hsym := hw2.contDiffAt (x := x).isSymmSndFDerivAt (by simp)
    have hdiv : ∑ i, jacobianEntry b x i i = 0 := hb_div x
    have hterm : ∀ i j, fderiv ℝ (R i i j) x (EuclideanSpace.single j 1)
        - (1 / 2) * fderiv ℝ (R i j j) x (EuclideanSpace.single i 1)
        - jacobianEntry b x i j * (∇ w x) i * (∇ w x) j =
        b x i * (∇ w x) i * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1)
          - (1 / 2) * (jacobianEntry b x i i * ((∇ w x) j * (∇ w x) j)) := by
      intro i j
      simp only [hR, fderiv_coord_mul_fderiv_mul_fderiv hbx hwx, gradient_apply, jacobianEntry]
      rw [hsym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
      ring
    have hzero : ∑ i, ∑ j, (1 / 2) * (jacobianEntry b x i i * ((∇ w x) j * (∇ w x) j)) = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hdiv]
      simp
    calc ⟪b x, ∇ w x⟫ * Δ w x
        = ∑ i, ∑ j, b x i * (∇ w x) i * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) := by
          rw [inner_eq_sum, laplacian_eq_sum, Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, (b x i * (∇ w x) i * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1)
          - (1 / 2) * (jacobianEntry b x i i * ((∇ w x) j * (∇ w x) j))) := by
          simp only [Finset.sum_sub_distrib, hzero, sub_zero]
      _ = ∑ i, ∑ j, (fderiv ℝ (R i i j) x (EuclideanSpace.single j 1)
            - (1 / 2) * fderiv ℝ (R i j j) x (EuclideanSpace.single i 1)
            - jacobianEntry b x i j * (∇ w x) i * (∇ w x) j) := by
          simp only [hterm]
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  -- Integrate the pointwise identity.
  have hJ_cont : ∀ i j, Continuous fun x => jacobianEntry b x i j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous.comp
      ((hb1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hg_cont : ∀ i, Continuous fun x => (∇ w x) i := fun i => by
    simp_rw [gradient_apply]
    exact hDw.continuous.clm_apply continuous_const
  have hS_cont : Continuous fun x =>
      ∑ i, ∑ j, jacobianEntry b x i j * (∇ w x) i * (∇ w x) j :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hJ_cont i j).mul (hg_cont i)).mul (hg_cont j)
  have hP_cont : Continuous fun x =>
      ∑ i, ∑ j, fderiv ℝ (R i i j) x (EuclideanSpace.single j 1) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hR_cont i i j _
  have hQ_cont : Continuous fun x =>
      ∑ i, ∑ j, fderiv ℝ (R i j j) x (EuclideanSpace.single i 1) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hR_cont i j j _
  have hP : ∫ x, ∑ i, ∑ j, fderiv ℝ (R i i j) x (EuclideanSpace.single j 1) ∂torusVolume = 0 :=
    integral_sum_sum_eq_zero (fun i j => hR_cont i i j _) fun i j => hR_int i i j _
  have hQ : ∫ x, ∑ i, ∑ j, fderiv ℝ (R i j j) x (EuclideanSpace.single i 1) ∂torusVolume = 0 :=
    integral_sum_sum_eq_zero (fun i j => hR_cont i j j _) fun i j => hR_int i j j _
  have hI : Integrable (fun x =>
      ∑ i, ∑ j, fderiv ℝ (R i i j) x (EuclideanSpace.single j 1)
        - (1 / 2) * ∑ i, ∑ j, fderiv ℝ (R i j j) x (EuclideanSpace.single i 1)) torusVolume :=
    integrable_torusVolume_of_continuous (hP_cont.sub (continuous_const.mul hQ_cont))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub hI (integrable_torusVolume_of_continuous hS_cont),
    integral_sub (integrable_torusVolume_of_continuous hP_cont)
      ((integrable_torusVolume_of_continuous hQ_cont).const_mul _),
    integral_const_mul, hP, hQ]
  ring

/-- The open unit cube is measurable. -/
private theorem measurableSet_unitCube : MeasurableSet (unitCube : Set (Vec n)) := by
  have h : (unitCube : Set (Vec n)) = WithLp.ofLp ⁻¹' Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [h]
  exact (WithLp.measurable_ofLp 2 _) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

/-- The gradient of a `C¹` function is continuous. -/
private theorem continuous_gradient {w : Vec n → ℝ} (hw : ContDiff ℝ 1 w) : Continuous (∇ w) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp (hw.continuous_fderiv one_ne_zero)

/-- `‖g‖²_{L²(𝕋ⁿ)} = ∫_{𝕋ⁿ} |g|²` for continuous `g`. -/
private theorem torusL2Norm_toReal_sq {g : Vec n → Vec n} (hg : Continuous g) :
    (torusL2Norm g).toReal ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂torusVolume := by
  have hint : Integrable (fun x => ‖g x‖ ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hg.norm.pow 2)
  have hmem : MemLp g 2 torusVolume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hint
  have h0 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂torusVolume := integral_nonneg fun x => by positivity
  rw [torusL2Norm, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

/-- **The drift bound** (graph node `lem:stationary-H3-estimate#drift-cancellation`, the first
inequality of `eq:H3-drift-bound`, `main-ndim-projection.tex` l.3129–3134): a constant `C_b`, chosen
before `w` and depending only on `b`, satisfies `|∫_{𝕋ⁿ} b·∇w Δw dx| ≤ C_b ‖∇w‖²_{L²}` for every
smooth `ℤⁿ`-periodic `w`. -/
theorem abs_integral_inner_gradient_mul_laplacian_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C, ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w →
      |∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume| ≤ C * (torusL2Norm (∇ w)).toReal ^ 2 := by
  have hb1 : ContDiff ℝ 1 b := contDiff_infty.1 hb 1
  obtain ⟨M, hM⟩ := isCompact_closedCube.exists_bound_of_continuousOn
    (hb1.continuous_fderiv one_ne_zero).continuousOn
  -- `C_b = n² M` with `M = sup_{[0,1]ⁿ} ‖D_x b‖`; it does not depend on `w`.
  refine ⟨(n : ℝ) ^ 2 * M, fun w hw hw_per => ?_⟩
  have hg : Continuous (∇ w) := continuous_gradient (contDiff_infty.1 hw 1)
  have hpt : ∀ x ∈ (unitCube : Set (Vec n)),
      ‖∑ i, ∑ j, jacobianEntry b x i j * (∇ w x) i * (∇ w x) j‖ ≤
        (n : ℝ) ^ 2 * M * ‖∇ w x‖ ^ 2 := by
    intro x hx
    have hMx : ‖fderiv ℝ b x‖ ≤ M := hM x (unitCube_subset_closedCube hx)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hMx
    have hJ : ∀ i j, |jacobianEntry b x i j| ≤ M := fun i j => by
      calc |jacobianEntry b x i j| = ‖fderiv ℝ b x (EuclideanSpace.single j 1) i‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ b x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖fderiv ℝ b x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Vec n)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ b x‖ := by rw [PiLp.norm_single]; simp
        _ ≤ M := hMx
    have hcoord : ∀ i, |(∇ w x) i| ≤ ‖∇ w x‖ := fun i => by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
    have hT : ∀ i j, |jacobianEntry b x i j * (∇ w x) i * (∇ w x) j| ≤ M * ‖∇ w x‖ ^ 2 :=
      fun i j => by
        rw [abs_mul, abs_mul, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hJ i j) (hcoord i) (abs_nonneg _) hM0) (hcoord j)
          (abs_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    rw [Real.norm_eq_abs]
    calc |∑ i, ∑ j, jacobianEntry b x i j * (∇ w x) i * (∇ w x) j|
        ≤ ∑ i, |∑ j, jacobianEntry b x i j * (∇ w x) i * (∇ w x) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |jacobianEntry b x i j * (∇ w x) i * (∇ w x) j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M * ‖∇ w x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hT i j
      _ = (n : ℝ) ^ 2 * M * ‖∇ w x‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [integral_inner_gradient_mul_laplacian hb hb_per hb_div hw hw_per, abs_neg,
    torusL2Norm_toReal_sq hg, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    (integrable_torusVolume_of_continuous (continuous_const.mul (hg.norm.pow 2)))
    (ae_restrict_of_forall_mem measurableSet_unitCube hpt)

end StationaryKFP
