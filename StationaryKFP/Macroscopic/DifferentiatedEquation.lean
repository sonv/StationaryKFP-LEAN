/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.StationaryFlux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The `x_k`-derivative of the stationary equation

Graph node `lem:stationary-H3-estimate#differentiated-equation` of `main-ndim-projection.tex`
(commit `1f1676f`, `eq:H3-differentiated-u-equation`, l.3065–3080):
differentiating `eq:stationary-u` in `x_k` and dividing by `−ε`,
`Δₓ uₖ + ∂ₖ ∇ₓ·(c u) − ε⁻¹ b·∇ₓ uₖ − ε⁻¹ (∂ₖ b)·∇ₓ u = 0`, where `uₖ = ∂ₖ u` and
`c = (D_x b) b`. This module proves, for smooth divergence-free `b` and a normalized smooth solution
`u` of `eq:stationary-approx` (l.228–231):
* `IsCorrectedStationaryDensity.inner_gradient_partial_eq`, the multiplied form
  `b·∇ₓ ∂ₖu = ε Δₓ ∂ₖu + ε ∂ₖ ∇ₓ·(c u) − (∂ₖ b)·∇ₓ u`, for every `ε` (the form used at
  l.3518–3527);
* `IsCorrectedStationaryDensity.laplacian_partial_add_eq_zero`, the displayed equation, for
  `ε ≠ 0`.

The proof differentiates, along `e_k`, the pointwise strong form
`b·∇ₓu = ε ∇ₓ·(∇ₓu + c u) = ε Δₓu + ε ∇ₓ·(c u)` (`inner_gradient_eq_mul_divergence`). On the left,
`∂ₖ (b·∇ₓu) = (∂ₖ b)·∇ₓu + b·∂ₖ∇ₓu` and `∂ₖ∇ₓu = ∇ₓ∂ₖu`; on the right, `∂ₖ Δₓu = Δₓ ∂ₖu`. Both
commutations follow from the symmetry of the second derivatives of the smooth functions `u` and
`∂ⱼu` (`ContDiffAt.isSymmSndFDerivAt`).

The smoothness of `u` is part of the frozen solution class `IsCorrectedStationaryDensity`
(`Defs`); positivity is not used. Nothing here assumes the Krein–Rutman theorem, the strong
maximum principle, elliptic regularity, or the existence or uniqueness of the solution: the
solution `u` is given.
-/

public section

open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Partial derivatives of smooth functions -/

/-- The derivative of `y ↦ H(y) c` for an operator-valued `H`: `∂_a (H c) = (∂_a H) c`. -/
private theorem fderiv_apply_const_apply_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Vec n → E →L[ℝ] F}
    {x : Vec n} (hH : DifferentiableAt ℝ H x) (c : E) (a : Vec n) :
    fderiv ℝ (fun y => H y c) x a = fderiv ℝ H x a c := by
  rw [(hH.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).fderiv]
  simp

/-- Partial derivatives of a smooth function commute: `∂_c ∂_a w = ∂_a ∂_c w`. -/
private theorem fderiv_partial_comm {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) (x a c : Vec n) :
    fderiv ℝ (fun y => fderiv ℝ w y a) x c = fderiv ℝ (fun y => fderiv ℝ w y c) x a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (contDiff_infty_iff_fderiv.1 hw).2.differentiable (by simp) x
  rw [fderiv_apply_const_apply_eq hd, fderiv_apply_const_apply_eq hd]
  exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq c a

/-- The Laplacian is the sum of the iterated partial derivatives `∂ⱼ (∂ⱼ w)`. -/
private theorem laplacian_eq_sum_partial {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) (x : Vec n) :
    Δ w x = ∑ j, fderiv ℝ (fun y => fderiv ℝ w y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (contDiff_infty_iff_fderiv.1 hw).2.differentiable (by simp) x
  rw [laplacian_eq_sum]
  simp only [fderiv_apply_const_apply_eq hd]

/-- The Laplacian of a smooth function is smooth. -/
private theorem contDiff_laplacian {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (Δ w) := by
  have hD2w : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ w)) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hw).2).2
  rw [show Δ w = fun y => ∑ j, fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) from funext (laplacian_eq_sum w)]
  exact ContDiff.sum fun j _ => (hD2w.clm_apply contDiff_const).clm_apply contDiff_const

/-- `∂_v Δw = Δ ∂_v w` for smooth `w`: the partial derivatives commute with each `∂ⱼ ∂ⱼ`. -/
private theorem fderiv_laplacian_eq {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) (x v : Vec n) :
    fderiv ℝ (Δ w) x v = Δ (fun y => fderiv ℝ w y v) x := by
  have hDw : ContDiff ℝ ∞ (fderiv ℝ w) := (contDiff_infty_iff_fderiv.1 hw).2
  have hpart : ∀ a, ContDiff ℝ ∞ fun y => fderiv ℝ w y a := fun a =>
    hDw.clm_apply contDiff_const
  have hpart2 : ∀ a c, ContDiff ℝ ∞ fun y => fderiv ℝ (fun y' => fderiv ℝ w y' a) y c :=
    fun a c => (contDiff_infty_iff_fderiv.1 (hpart a)).2.clm_apply contDiff_const
  have hcomm : ∀ a, (fun y => fderiv ℝ (fun y' => fderiv ℝ w y' a) y v) =
      fun y => fderiv ℝ (fun y' => fderiv ℝ w y' v) y a := fun a =>
    funext fun y => fderiv_partial_comm hw y a v
  rw [show Δ w = fun y => ∑ j, fderiv ℝ (fun y' => fderiv ℝ w y' (EuclideanSpace.single j 1)) y
      (EuclideanSpace.single j 1) from funext (laplacian_eq_sum_partial hw),
    fderiv_fun_sum fun j _ => (hpart2 _ _).differentiable (by simp) x,
    laplacian_eq_sum_partial (hpart v), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_partial_comm (hpart _) x _ v, hcomm]

/-- `∂_v ∇w = ∇ ∂_v w` for smooth `w`. -/
private theorem fderiv_gradient_eq {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) (x v : Vec n) :
    fderiv ℝ (∇ w) x v = ∇ (fun y => fderiv ℝ w y v) x := by
  ext i
  have h1 := (hasFDerivAt_coord
    (((contDiff_gradient hw).differentiable (by simp)) x).hasFDerivAt i).fderiv
  have hcoord : (fun y => (∇ w y) i) = fun y => fderiv ℝ w y (EuclideanSpace.single i 1) :=
    funext fun y => gradient_apply w y i
  rw [hcoord] at h1
  have h2 := congrArg (fun L : Vec n →L[ℝ] ℝ => L v) h1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.proj_apply] at h2
  rw [gradient_apply, fderiv_partial_comm hw x v, h2]

/-! ### The differentiated equation -/

/-- **The `x_k`-derivative of the stationary equation**, multiplied form (graph node
`lem:stationary-H3-estimate#differentiated-equation`, `eq:H3-differentiated-u-equation`,
`main-ndim-projection.tex` l.3065–3080, in the form used at l.3518–3527): for smooth
divergence-free `b`, every `ε` and a normalized smooth solution `u` of `eq:stationary-approx`,
`b·∇ₓ ∂ₖu = ε Δₓ ∂ₖu + ε ∂ₖ ∇ₓ·(c u) − (∂ₖ b)·∇ₓ u` at every point, where `c = (D_x b) b`. -/
theorem IsCorrectedStationaryDensity.inner_gradient_partial_eq {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) (k : Fin n) (x : Vec n) :
    ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x⟫ =
      ε * Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x
        + ε * fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
            (EuclideanSpace.single k 1)
        - ⟪fderiv ℝ b x (EuclideanSpace.single k 1), ∇ u x⟫ := by
  have hus : ContDiff ℝ ∞ u := hu.1
  have hgu : ContDiff ℝ ∞ (∇ u) := contDiff_gradient hus
  have huc : ContDiff ℝ ∞ fun y => u y • acceleration b y := hus.smul (contDiff_acceleration hb)
  -- `∇·(u c)` is smooth
  have hD : ContDiff ℝ ∞ fun y => divergence (fun x'' => u x'' • acceleration b x'') y := by
    simp only [divergence]
    exact ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
      ((contDiff_infty_iff_fderiv.1 huc).2.clm_apply contDiff_const)
  -- the strong form `b·∇u = ε Δu + ε ∇·(u c)`, as an identity of functions
  have hfun : (fun y => ⟪b y, ∇ u y⟫) = fun y =>
      ε * Δ u y + ε * divergence (fun x'' => u x'' • acceleration b x'') y := by
    funext y
    rw [inner_gradient_eq_mul_divergence hb hb_div hu y,
      divergence_add (hgu.differentiable (by simp) y) (huc.differentiable (by simp) y),
      ← laplacian_eq_divergence_gradient hus y, mul_add]
  -- differentiate it along `e_k`
  have h : fderiv ℝ (fun y => ⟪b y, ∇ u y⟫) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y => ε * Δ u y + ε * divergence (fun x'' => u x'' • acceleration b x'') y) x
        (EuclideanSpace.single k 1) := by
    rw [hfun]
  rw [fderiv_inner_apply ℝ (hb.differentiable (by simp) x) (hgu.differentiable (by simp) x),
    fderiv_gradient_eq hus,
    ((((contDiff_laplacian hus).differentiable (by simp) x).hasFDerivAt.const_mul ε).fun_add
      ((hD.differentiable (by simp) x).hasFDerivAt.const_mul ε)).fderiv] at h
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rw [fderiv_laplacian_eq hus] at h
  linarith

/-- **The `x_k`-derivative of the stationary equation** `eq:H3-differentiated-u-equation` (graph
node `lem:stationary-H3-estimate#differentiated-equation`, `main-ndim-projection.tex`
l.3065–3080): for smooth divergence-free `b`, `ε ≠ 0` and a normalized smooth solution `u` of
`eq:stationary-approx`, `uₖ = ∂ₖ u` satisfies
`Δₓ uₖ + ∂ₖ ∇ₓ·(c u) − ε⁻¹ b·∇ₓ uₖ − ε⁻¹ (∂ₖ b)·∇ₓ u = 0` at every point, where
`c = (D_x b) b`. -/
theorem IsCorrectedStationaryDensity.laplacian_partial_add_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : ε ≠ 0)
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) (k : Fin n) (x : Vec n) :
    Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x
      + fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
          (EuclideanSpace.single k 1)
      - ε⁻¹ * ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x⟫
      - ε⁻¹ * ⟪fderiv ℝ b x (EuclideanSpace.single k 1), ∇ u x⟫ = 0 := by
  rw [hu.inner_gradient_partial_eq hb hb_div k x]
  field_simp
  ring

end StationaryKFP
