/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Approximation.CorrectorFormula
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Bounded
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise bounds for the kinetic corrector

Graph node `lem:stationary-residual-bound#corrector-pointwise` of
`main-ndim-projection.tex` (commit `1f1676f`, l.3277–3302): the bounds `eq:g-stationary-pointwise`,
`eq:gy-stationary-pointwise` and `eq:gx-stationary-pointwise` for the kinetic corrector
`g[a] = −y·(∇ₓ a + c a) − ½ a (y⊗y − Id) : S` (`kineticCorrector`):
`|g[a]| ≤ C (1 + |y|²)(|a| + |∇ₓ a|)`, `|∇_y g[a]| ≤ C (1 + |y|)(|a| + |∇ₓ a|)` and
`|∇ₓ g[a]| ≤ C (1 + |y|²)(|D²ₓ a| + |∇ₓ a| + |a|)`, with `a` and its derivatives taken at `x` and
a constant `C` that depends only on `n` and on the smooth periodic drift `b`.

The source states the bounds for the solution `u = u_ε` and uses only the formula of the
corrector (l.3277–3278). They are proved here for every `C²` density `a`, so for the solution they
need only its smoothness, which is part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`). Nothing here uses the equation, positivity, the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the existence or
uniqueness of the solution.

The proof starts from the formula `eq:corrector-formula` (`kineticCorrector_eq_jacobian`):
since `(y⊗y − Id) : D_x b = ⟪y, (D_x b) y⟫ − ∇ₓ·b`,
`g[a](x, y) = −(Dₓ a) y − a q(x, y)` with `q = ⟪y, c⟫ + ½ (⟪y, (D_x b) y⟫ − ∇ₓ·b)`. The derivatives
of this polynomial in `y` are bounded at each `x` by the values at `x` of `a`, `Dₓ a`, `D²ₓ a`, of
`c`, `D_x b`, `∇ₓ·b` and of their first derivatives. The last six are bounded uniformly, since `b`
is smooth and `ℤⁿ`-periodic (`IsPeriodic.exists_norm_le`).
-/

public section

open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The corrector as a polynomial of degree two in `y` -/

/-- The coordinates of `(D_x b) y`: `((D_x b) y)ᵢ = ∑ⱼ yⱼ Aᵢⱼ`. -/
private theorem fderiv_apply_coord (b : Vec n → Vec n) (x y : Vec n) (i : Fin n) :
    (fderiv ℝ b x y) i = ∑ j, y j * jacobianEntry b x i j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
  simp [map_sum, jacobianEntry]

/-- `(y⊗y − Id) : D_x b = ⟪y, (D_x b) y⟫ − ∇ₓ·b`. -/
private theorem sum_hermiteQuadratic_mul_jacobianEntry (b : Vec n → Vec n) (x y : Vec n) :
    ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j =
      ⟪y, fderiv ℝ b x y⟫ - divergence b x := by
  simp only [hermiteQuadratic, sub_mul, Finset.sum_sub_distrib, inner_eq_sum,
    fderiv_apply_coord b x y, divergence, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `g[a](x, y) = −(Dₓ a) y − a q(x, y)`, where `q = ⟪y, c⟫ + ½ (⟪y, (D_x b) y⟫ − ∇ₓ·b)`. -/
private theorem kineticCorrector_eq (b : Vec n → Vec n) (a : Vec n → ℝ) (x y : Vec n) :
    kineticCorrector b a (∇ a) (x, y) =
      -fderiv ℝ a x y - a x * (⟪y, acceleration b x⟫
        + 1 / 2 * (⟪y, fderiv ℝ b x y⟫ - divergence b x)) := by
  rw [kineticCorrector_eq_jacobian, sum_hermiteQuadratic_mul_jacobianEntry, inner_add_right,
    inner_smul_right, inner_gradient_right]
  simp only [conj_trivial]
  ring

/-- The norm of the gradient is the norm of the derivative. -/
private theorem norm_gradient_eq (f : Vec n → ℝ) (x : Vec n) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  simp only [gradient, LinearIsometryEquiv.norm_map]

/-- The divergence of a smooth vector field is smooth. -/
private theorem contDiff_divergence {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (divergence b) := by
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  unfold divergence
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp
    (hDb.clm_apply (contDiff_const (c := (EuclideanSpace.single i 1 : Vec n))))

/-- The divergence of a periodic vector field is periodic. -/
private theorem isPeriodic_divergence {b : Vec n → Vec n} (hb_per : IsPeriodic b) :
    IsPeriodic (divergence b) := fun z x => by
  simp only [divergence, hb_per.isPeriodic_fderiv z x]

/-! ### The bounds at a fixed point -/

/-- `|g[a](x, y)| ≤ (1 + |y|²)(|∇ₓ a| + |a| (|c| + |D_x b| + |∇ₓ·b|))`. -/
private theorem abs_kineticCorrector_le (b : Vec n → Vec n) (a : Vec n → ℝ) (x y : Vec n) :
    |kineticCorrector b a (∇ a) (x, y)| ≤
      (1 + ‖y‖ ^ 2) * (‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖
        + |divergence b x|)) := by
  rw [kineticCorrector_eq]
  have hy := norm_nonneg y
  have h₁ : |fderiv ℝ a x y| ≤ ‖∇ a x‖ * ‖y‖ := by
    rw [norm_gradient_eq, ← Real.norm_eq_abs]
    exact (fderiv ℝ a x).le_opNorm y
  have h₂ : |⟪y, acceleration b x⟫| ≤ ‖y‖ * ‖acceleration b x‖ := abs_real_inner_le_norm _ _
  have h₃ : |⟪y, fderiv ℝ b x y⟫| ≤ ‖fderiv ℝ b x‖ * ‖y‖ ^ 2 := by
    calc |⟪y, fderiv ℝ b x y⟫| ≤ ‖y‖ * ‖fderiv ℝ b x y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖fderiv ℝ b x‖ * ‖y‖) := by gcongr; exact (fderiv ℝ b x).le_opNorm y
      _ = ‖fderiv ℝ b x‖ * ‖y‖ ^ 2 := by ring
  have hT₁ : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₂ : ‖y‖ ^ 2 / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₃ : (1 : ℝ) / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  calc |-fderiv ℝ a x y - a x * (⟪y, acceleration b x⟫
        + 1 / 2 * (⟪y, fderiv ℝ b x y⟫ - divergence b x))|
      ≤ |fderiv ℝ a x y| + |a x| * (|⟪y, acceleration b x⟫|
        + 1 / 2 * (|⟪y, fderiv ℝ b x y⟫| + |divergence b x|)) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul]
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
        exact abs_sub _ _
    _ ≤ ‖∇ a x‖ * ‖y‖ + |a x| * (‖y‖ * ‖acceleration b x‖
        + 1 / 2 * (‖fderiv ℝ b x‖ * ‖y‖ ^ 2 + |divergence b x|)) := by gcongr
    _ = ‖∇ a x‖ * ‖y‖ + |a x| * ‖acceleration b x‖ * ‖y‖
        + |a x| * ‖fderiv ℝ b x‖ * (‖y‖ ^ 2 / 2) + |a x| * |divergence b x| * (1 / 2) := by ring
    _ ≤ ‖∇ a x‖ * (1 + ‖y‖ ^ 2) + |a x| * ‖acceleration b x‖ * (1 + ‖y‖ ^ 2)
        + |a x| * ‖fderiv ℝ b x‖ * (1 + ‖y‖ ^ 2) + |a x| * |divergence b x| * (1 + ‖y‖ ^ 2) := by
        gcongr
    _ = (1 + ‖y‖ ^ 2) * (‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖
        + |divergence b x|)) := by ring

/-- `|∇_y g[a](x, y)| ≤ (1 + |y|)(|∇ₓ a| + |a| (|c| + |D_x b|))`. -/
private theorem norm_gradient_kineticCorrector_snd_le (b : Vec n → Vec n) (a : Vec n → ℝ)
    (x y : Vec n) :
    ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖ ≤
      (1 + ‖y‖) * (‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖)) := by
  set c := acceleration b x
  set B := fderiv ℝ b x
  set d := divergence b x
  have hf : (fun y' => kineticCorrector b a (∇ a) (x, y')) =
      fun y' => -fderiv ℝ a x y' - a x * (⟪y', c⟫ + 1 / 2 * (⟪y', B y'⟫ - d)) :=
    funext fun y' => kineticCorrector_eq b a x y'
  have h₁ : HasFDerivAt (fun y' : Vec n => ⟪y', c⟫) (innerSL ℝ c) y := by
    have e : (fun y' : Vec n => ⟪y', c⟫) = ⇑(innerSL ℝ c) :=
      funext fun y' => by rw [innerSL_apply_apply, real_inner_comm]
    rw [e]
    exact (innerSL ℝ c).hasFDerivAt
  have h₂ : HasFDerivAt (fun y' : Vec n => ⟪y', B y'⟫)
      ((innerSL ℝ y).comp B + innerSL ℝ (B y)) y :=
    ((hasFDerivAt_id y).inner ℝ B.hasFDerivAt).congr_fderiv (by
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm])
  have hq := h₁.fun_add ((h₂.sub_const d).const_mul (1 / 2))
  have hd := (fderiv ℝ a x).hasFDerivAt.fun_neg.fun_sub (hq.const_mul (a x))
  rw [hf, norm_gradient_eq, hd.fderiv]
  have hy := norm_nonneg y
  have hB : ‖innerSL ℝ c + (1 / 2 : ℝ) • ((innerSL ℝ y).comp B + innerSL ℝ (B y))‖ ≤
      ‖c‖ + ‖B‖ * ‖y‖ := by
    calc _ ≤ ‖innerSL ℝ c‖ + ‖(1 / 2 : ℝ) • ((innerSL ℝ y).comp B + innerSL ℝ (B y))‖ :=
          norm_add_le _ _
      _ ≤ ‖c‖ + 1 / 2 * (‖innerSL ℝ y‖ * ‖B‖ + ‖innerSL ℝ (B y)‖) := by
          rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (by norm_num)]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _)
      _ ≤ ‖c‖ + 1 / 2 * (‖y‖ * ‖B‖ + ‖B‖ * ‖y‖) := by
          rw [innerSL_apply_norm, innerSL_apply_norm]
          gcongr
          exact B.le_opNorm y
      _ = ‖c‖ + ‖B‖ * ‖y‖ := by ring
  calc ‖-fderiv ℝ a x - a x •
        (innerSL ℝ c + (1 / 2 : ℝ) • ((innerSL ℝ y).comp B + innerSL ℝ (B y)))‖
      ≤ ‖fderiv ℝ a x‖ + |a x| * (‖c‖ + ‖B‖ * ‖y‖) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        gcongr
    _ ≤ (1 + ‖y‖) * (‖∇ a x‖ + |a x| * (‖c‖ + ‖B‖)) := by
        rw [norm_gradient_eq]
        have := abs_nonneg (a x)
        have := norm_nonneg (fderiv ℝ a x)
        have := norm_nonneg c
        have := norm_nonneg B
        nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (a x)) (norm_nonneg B)) hy,
          mul_nonneg (mul_nonneg (abs_nonneg (a x)) (norm_nonneg c)) hy,
          mul_nonneg (norm_nonneg (fderiv ℝ a x)) hy]

/-- The derivative of `x ↦ (D_x w)(x) v`. -/
private theorem hasFDerivAt_fderiv_apply_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : Vec n → F} {x : Vec n} (hw : DifferentiableAt ℝ (fderiv ℝ w) x)
    (v : Vec n) :
    HasFDerivAt (fun y => fderiv ℝ w y v) ((fderiv ℝ (fderiv ℝ w) x).flip v) x := by
  simpa using hw.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

/-- `|∇ₓ g[a](x, y)| ≤ (1 + |y|²)(|D²ₓ a| + |a| (|D c| + |D²b| + |D(∇ₓ·b)|)
+ |∇ₓ a| (|c| + |D_x b| + |∇ₓ·b|))`. -/
private theorem norm_gradient_kineticCorrector_fst_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) (x y : Vec n) :
    ‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖ ≤
      (1 + ‖y‖ ^ 2) * (‖fderiv ℝ (fderiv ℝ a) x‖
        + |a x| * (‖fderiv ℝ (acceleration b) x‖ + ‖fderiv ℝ (fderiv ℝ b) x‖
          + ‖fderiv ℝ (divergence b) x‖)
        + ‖∇ a x‖ * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|)) := by
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have hc : HasFDerivAt (acceleration b) (fderiv ℝ (acceleration b) x) x :=
    ((contDiff_acceleration hb).differentiable (by simp) x).hasFDerivAt
  have hB := hasFDerivAt_fderiv_apply_const (hDb.differentiable (by simp) x) y
  have hdv : HasFDerivAt (divergence b) (fderiv ℝ (divergence b) x) x :=
    ((contDiff_divergence hb).differentiable (by simp) x).hasFDerivAt
  have hDa : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have haD : HasFDerivAt a (fderiv ℝ a x) x := (ha.differentiable (by simp) x).hasFDerivAt
  have hA := hasFDerivAt_fderiv_apply hDa y
  set q' : Vec n →L[ℝ] ℝ := (innerSL ℝ y).comp (fderiv ℝ (acceleration b) x)
    + (1 / 2 : ℝ) • ((innerSL ℝ y).comp ((fderiv ℝ (fderiv ℝ b) x).flip y)
      - fderiv ℝ (divergence b) x)
  have hq : HasFDerivAt (fun x' => ⟪y, acceleration b x'⟫
      + 1 / 2 * (⟪y, fderiv ℝ b x' y⟫ - divergence b x')) q' x :=
    ((innerSL ℝ y).hasFDerivAt.comp x hc).fun_add
      ((((innerSL ℝ y).hasFDerivAt.comp x hB).fun_sub hdv).const_mul (1 / 2))
  have hd := hA.fun_neg.fun_sub (haD.fun_mul hq)
  have hf : (fun x' => kineticCorrector b a (∇ a) (x', y)) =
      fun x' => -fderiv ℝ a x' y - a x' * (⟪y, acceleration b x'⟫
        + 1 / 2 * (⟪y, fderiv ℝ b x' y⟫ - divergence b x')) :=
    funext fun x' => kineticCorrector_eq b a x' y
  rw [hf, norm_gradient_eq, hd.fderiv]
  have hy := norm_nonneg y
  have hq'_le : ‖q'‖ ≤ ‖y‖ * ‖fderiv ℝ (acceleration b) x‖
      + 1 / 2 * (‖fderiv ℝ (fderiv ℝ b) x‖ * ‖y‖ ^ 2 + ‖fderiv ℝ (divergence b) x‖) := by
    calc ‖q'‖ ≤ ‖(innerSL ℝ y).comp (fderiv ℝ (acceleration b) x)‖
          + ‖(1 / 2 : ℝ) • ((innerSL ℝ y).comp ((fderiv ℝ (fderiv ℝ b) x).flip y)
            - fderiv ℝ (divergence b) x)‖ := norm_add_le _ _
      _ ≤ ‖y‖ * ‖fderiv ℝ (acceleration b) x‖
          + 1 / 2 * (‖y‖ * (‖fderiv ℝ (fderiv ℝ b) x‖ * ‖y‖) + ‖fderiv ℝ (divergence b) x‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])
          · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            rw [innerSL_apply_norm]
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
              (by rw [ContinuousLinearMap.opNorm_flip])
      _ = _ := by ring
  have hq_le : |⟪y, acceleration b x⟫ + 1 / 2 * (⟪y, fderiv ℝ b x y⟫ - divergence b x)| ≤
      ‖y‖ * ‖acceleration b x‖ + 1 / 2 * (‖fderiv ℝ b x‖ * ‖y‖ ^ 2 + |divergence b x|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    · exact abs_real_inner_le_norm _ _
    · refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      calc |⟪y, fderiv ℝ b x y⟫| ≤ ‖y‖ * ‖fderiv ℝ b x y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖fderiv ℝ b x‖ * ‖y‖) := by gcongr; exact (fderiv ℝ b x).le_opNorm y
        _ = ‖fderiv ℝ b x‖ * ‖y‖ ^ 2 := by ring
  have hA_le : ‖(fderiv ℝ (fderiv ℝ a) x).flip y‖ ≤ ‖fderiv ℝ (fderiv ℝ a) x‖ * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])
  have hT₁ : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₂ : ‖y‖ ^ 2 / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₃ : (1 : ℝ) / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  calc ‖-(fderiv ℝ (fderiv ℝ a) x).flip y - (a x • q' + (⟪y, acceleration b x⟫
        + 1 / 2 * (⟪y, fderiv ℝ b x y⟫ - divergence b x)) • fderiv ℝ a x)‖
      ≤ ‖fderiv ℝ (fderiv ℝ a) x‖ * ‖y‖ + |a x| * (‖y‖ * ‖fderiv ℝ (acceleration b) x‖
        + 1 / 2 * (‖fderiv ℝ (fderiv ℝ b) x‖ * ‖y‖ ^ 2 + ‖fderiv ℝ (divergence b) x‖))
        + (‖y‖ * ‖acceleration b x‖ + 1 / 2 * (‖fderiv ℝ b x‖ * ‖y‖ ^ 2 + |divergence b x|))
          * ‖fderiv ℝ a x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, add_assoc]
        refine add_le_add hA_le ((norm_add_le _ _).trans ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
    _ = ‖fderiv ℝ (fderiv ℝ a) x‖ * ‖y‖ + |a x| * ‖fderiv ℝ (acceleration b) x‖ * ‖y‖
        + |a x| * ‖fderiv ℝ (fderiv ℝ b) x‖ * (‖y‖ ^ 2 / 2)
        + |a x| * ‖fderiv ℝ (divergence b) x‖ * (1 / 2)
        + ‖fderiv ℝ a x‖ * ‖acceleration b x‖ * ‖y‖
        + ‖fderiv ℝ a x‖ * ‖fderiv ℝ b x‖ * (‖y‖ ^ 2 / 2)
        + ‖fderiv ℝ a x‖ * |divergence b x| * (1 / 2) := by ring
    _ ≤ ‖fderiv ℝ (fderiv ℝ a) x‖ * (1 + ‖y‖ ^ 2)
        + |a x| * ‖fderiv ℝ (acceleration b) x‖ * (1 + ‖y‖ ^ 2)
        + |a x| * ‖fderiv ℝ (fderiv ℝ b) x‖ * (1 + ‖y‖ ^ 2)
        + |a x| * ‖fderiv ℝ (divergence b) x‖ * (1 + ‖y‖ ^ 2)
        + ‖fderiv ℝ a x‖ * ‖acceleration b x‖ * (1 + ‖y‖ ^ 2)
        + ‖fderiv ℝ a x‖ * ‖fderiv ℝ b x‖ * (1 + ‖y‖ ^ 2)
        + ‖fderiv ℝ a x‖ * |divergence b x| * (1 + ‖y‖ ^ 2) := by gcongr
    _ = _ := by rw [norm_gradient_eq]; ring

/-! ### The uniform bounds -/

/-- **Pointwise bounds for the corrector** (graph node
`lem:stationary-residual-bound#corrector-pointwise`; `eq:g-stationary-pointwise`,
`eq:gy-stationary-pointwise` and `eq:gx-stationary-pointwise`, l.3277–3302): there is `C`,
depending only on `n` and `b`, such that for every `C²` density `a` and all `x`, `y`,
`|g[a]| ≤ C (1 + |y|²)(|a| + |∇ₓ a|)`, `|∇_y g[a]| ≤ C (1 + |y|)(|a| + |∇ₓ a|)` and
`|∇ₓ g[a]| ≤ C (1 + |y|²)(|D²ₓ a| + |∇ₓ a| + |a|)`, with `a` and its derivatives taken at `x`. -/
theorem exists_kineticCorrector_pointwise_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ 2 a → ∀ x y : Vec n,
      |kineticCorrector b a (∇ a) (x, y)| ≤ C * (1 + ‖y‖ ^ 2) * (|a x| + ‖∇ a x‖) ∧
      ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖ ≤
        C * (1 + ‖y‖) * (|a x| + ‖∇ a x‖) ∧
      ‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖ ≤
        C * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hdv : ContDiff ℝ ∞ (divergence b) := contDiff_divergence hb
  have hc_per := hb_per.isPeriodic_acceleration
  have hDb_per := hb_per.isPeriodic_fderiv
  have hdv_per := isPeriodic_divergence hb_per
  obtain ⟨C₁, hC₁⟩ := hc_per.exists_norm_le hc.continuous
  obtain ⟨C₂, hC₂⟩ := hc_per.isPeriodic_fderiv.exists_norm_le (hc.continuous_fderiv (by simp))
  obtain ⟨C₃, hC₃⟩ := hDb_per.exists_norm_le hDb.continuous
  obtain ⟨C₄, hC₄⟩ := hDb_per.isPeriodic_fderiv.exists_norm_le (hDb.continuous_fderiv (by simp))
  obtain ⟨C₅, hC₅⟩ := hdv_per.exists_norm_le hdv.continuous
  obtain ⟨C₆, hC₆⟩ := hdv_per.isPeriodic_fderiv.exists_norm_le (hdv.continuous_fderiv (by simp))
  have h₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have h₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have h₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0)
  have h₄ : 0 ≤ C₄ := (norm_nonneg _).trans (hC₄ 0)
  have h₅ : 0 ≤ C₅ := (norm_nonneg _).trans (hC₅ 0)
  have h₆ : 0 ≤ C₆ := (norm_nonneg _).trans (hC₆ 0)
  set C := 1 + C₁ + C₂ + C₃ + C₄ + C₅ + C₆
  refine ⟨C, by positivity, fun a ha x y => ⟨?_, ?_, ?_⟩⟩
  · have hd : |divergence b x| ≤ C₅ := (Real.norm_eq_abs _).symm.trans_le (hC₅ x)
    have hK : ‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|) ≤
        C * (|a x| + ‖∇ a x‖) := by
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hC₁ x) (hC₃ x)) hd)
        (abs_nonneg (a x))
      nlinarith [abs_nonneg (a x), norm_nonneg (∇ a x)]
    calc _ ≤ _ := abs_kineticCorrector_le b a x y
      _ ≤ (1 + ‖y‖ ^ 2) * (C * (|a x| + ‖∇ a x‖)) := by gcongr
      _ = C * (1 + ‖y‖ ^ 2) * (|a x| + ‖∇ a x‖) := by ring
  · have hK : ‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖) ≤
        C * (|a x| + ‖∇ a x‖) := by
      have := mul_le_mul_of_nonneg_left (add_le_add (hC₁ x) (hC₃ x)) (abs_nonneg (a x))
      nlinarith [abs_nonneg (a x), norm_nonneg (∇ a x)]
    calc _ ≤ _ := norm_gradient_kineticCorrector_snd_le b a x y
      _ ≤ (1 + ‖y‖) * (C * (|a x| + ‖∇ a x‖)) := by gcongr
      _ = C * (1 + ‖y‖) * (|a x| + ‖∇ a x‖) := by ring
  · have hd : |divergence b x| ≤ C₅ := (Real.norm_eq_abs _).symm.trans_le (hC₅ x)
    have h2 : ‖iteratedFDeriv ℝ 2 a x‖ = ‖fderiv ℝ (fderiv ℝ a) x‖ := by
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := a) (x := x) (n := 1)
      rw [norm_iteratedFDeriv_one] at h
      exact h.symm
    have hK : ‖fderiv ℝ (fderiv ℝ a) x‖
        + |a x| * (‖fderiv ℝ (acceleration b) x‖ + ‖fderiv ℝ (fderiv ℝ b) x‖
          + ‖fderiv ℝ (divergence b) x‖)
        + ‖∇ a x‖ * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|) ≤
        C * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
      have e₁ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hC₂ x) (hC₄ x)) (hC₆ x))
        (abs_nonneg (a x))
      have e₂ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hC₁ x) (hC₃ x)) hd)
        (norm_nonneg (∇ a x))
      rw [h2]
      nlinarith [abs_nonneg (a x), norm_nonneg (∇ a x), norm_nonneg (fderiv ℝ (fderiv ℝ a) x)]
    calc _ ≤ _ := norm_gradient_kineticCorrector_fst_le hb ha x y
      _ ≤ (1 + ‖y‖ ^ 2) * (C * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)) := by gcongr
      _ = C * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by ring

end StationaryKFP
