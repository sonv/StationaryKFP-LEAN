/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Approximation.CorrectorFormula
import StationaryKFP.Approximation.CorrectorMoments
import StationaryKFP.Approximation.CorrectorPointwise
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Approximation.TransportMoments
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.Moments
import StationaryKFP.Torus.Bounded
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The Gaussian moments of the transported corrector and of the residual

This module formalizes the graph nodes `prop:stationary-profile#residual-mean-zero` (statement
l.1545, proof l.1574–1580) and `lem:stationary-residual-first-moment#moment-formula` (l.3465–3485)
of `main-ndim-projection.tex` (commit `1f1676f`). For the kinetic corrector `g[u]`
(`kineticCorrector`), the transport operator `𝒯` (`transportOperator`), the diffusion operator
`G u = ∇ₓ·(∇ₓ u + c u)` (`diffusionOperator`) and the residual `R = G u + 𝒯 g[u]`
(`stationaryResidual`), with `α = ∇ₓ u + c u`, `A = D_x b` (`jacobianEntry`) and the strain rate
`S` (`strainRate`):

- `maxwellianProjection_transportOperator_kineticCorrector`: `Π 𝒯 g[u] = −G u` (l.1574–1578);
- `maxwellianProjection_stationaryResidual`: `Π R = 0` (`eq:stationary-profile-residual`, l.1545);
- `maxwellianProjection_coord_mul_diffusionOperator`: `Π (yᵢ G u) = 0` (l.3465–3470);
- `maxwellianProjection_coord_mul_stationaryResidual`: `Π (yᵢ R) = Π (yᵢ 𝒯 g[u])` (l.3465–3470);
- `maxwellianProjection_coord_mul_transportOperator_kineticCorrector`
  (`eq:first-moment-Tg-formula`, l.3472–3485):
  `Π (yᵢ 𝒯 g[u]) = −(b·∇ₓ) αᵢ − ∑ₘ ∂ₘ(u Sᵢₘ) − ∑ₘ Aᵢₘ αₘ`.

The source states these for the solution `u = u_ε`. They are proved here for every smooth
`ℤⁿ`-periodic `u`; `Π (yᵢ G u) = 0` holds for every `u`, and `Π (yᵢ R) = Π (yᵢ 𝒯 g[u])` for every
smooth `u`. For the solution they need only its smoothness and periodicity, which are part of the
frozen solution class `IsCorrectedStationaryDensity` (`Defs`); positivity is not used. Nothing
here assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the
existence or uniqueness of the solution.

The proofs are the source's. `eq:T-projection` and `eq:T-first-moment`
(`maxwellianProjection_transportOperator`, `maxwellianProjection_coord_mul_transportOperator`) are
applied to `f = g[u]`. Their premise, one function `G(y)` with finite Gaussian moments of all
orders that bounds `g[u]` and `D g[u]` uniformly in `x`, is `G(y) = K (1 + |y|)²`, from the
pointwise bounds `exists_kineticCorrector_pointwise_le` and the boundedness of `u`, `∇ₓ u` and
`D²ₓ u` for a smooth periodic `u`. The corrector moments of `eq:g-corrector-moments`
(`Π g[u] = 0`, `∫ yᵢ M g[u] dy = −αᵢ`, `∫ yᵢ yₘ M g[u] dy = −u Sᵢₘ`), `𝓑 = c + A y` and
`∇ₓ·b = 0` then give the formulas. `G u` does not depend on `y`, so `Π (G u) = G u` and
`Π (yᵢ G u) = 0` (`integral_maxwellian`, `integral_coord_mul_maxwellian`).

Splitting `Π` over `R` needs the integrability of `y ↦ 𝒯 g[u](x, y) M(y)` and
`y ↦ yᵢ 𝒯 g[u](x, y) M(y)` at each fixed `x`. By `eq:T-decomposition`
(`transportOperator_eq_decomposition`), `𝒯 g[u](x, ·)` is continuous and bounded by
`C_x (1 + |y|)⁴`, where `C_x` depends on finitely many derivatives of `u` and `b` at `x`. This
bound needs no periodicity, and its ingredients at a fixed point are private to
`StationaryKFP.Approximation.CorrectorPointwise`, so they are repeated here.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## The corrector at a fixed point

Verbatim copies of the private helpers of `StationaryKFP.Approximation.CorrectorPointwise`, except
its periodicity lemma: `maxwellianProjection_coord_mul_stationaryResidual` assumes no periodicity,
so the uniform bound `exists_kineticCorrector_pointwise_le` does not apply to it, and the bounds at
a fixed `x` behind that theorem are private to its module. -/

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

/-! ## Integrability at a fixed point and the domination premise

### Integrability against the Maxwellian -/

/-- A continuous function of polynomial growth is integrable against `M`. -/
private theorem integrable_mul_maxwellian_of_le {F : Vec n → ℝ} (hF : Continuous F) {K : ℝ}
    {m : ℕ} (hFK : ∀ y, |F y| ≤ K * (1 + ‖y‖) ^ m) :
    Integrable fun y => F y * maxwellian y := by
  refine ((integrable_one_add_norm_pow_mul_maxwellian m).const_mul K).mono'
    (hF.mul contDiff_maxwellian.continuous).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (maxwellian_pos y), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hFK y) (maxwellian_pos y).le

/-- `|yₖ| ≤ 1 + |y|`. -/
private theorem abs_coord_le_one_add (y : Vec n) (k : Fin n) : |y k| ≤ 1 * (1 + ‖y‖) ^ 1 := by
  have h : |y k| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y k
  linarith [norm_nonneg y]

/-- For fixed `x`, the corrector `g[a](x, ·)` is continuous. -/
private theorem continuous_kineticCorrector (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) : Continuous fun y => kineticCorrector b a Da (x, y) := by
  simp only [kineticCorrector, hermiteQuadratic]
  fun_prop

/-- `P g[a](x, ·) M` is integrable when `P` is continuous and of polynomial growth. -/
private theorem integrable_mul_kineticCorrector_mul_maxwellian (b : Vec n → Vec n)
    (a : Vec n → ℝ) (x : Vec n) {P : Vec n → ℝ} (hP : Continuous P) {K : ℝ} {m : ℕ}
    (hPK : ∀ y, |P y| ≤ K * (1 + ‖y‖) ^ m) :
    Integrable fun y => P y * kineticCorrector b a (∇ a) (x, y) * maxwellian y := by
  have hK₀ : 0 ≤ ‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|) := by
    positivity
  refine integrable_mul_maxwellian_of_le
    (K := K * (‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|)))
    (m := m + 2) (hP.mul (continuous_kineticCorrector b a (∇ a) x)) fun y => ?_
  have hy : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
  rw [abs_mul]
  calc |P y| * |kineticCorrector b a (∇ a) (x, y)|
      ≤ (K * (1 + ‖y‖) ^ m) * ((1 + ‖y‖ ^ 2) * (‖∇ a x‖
        + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|))) :=
        mul_le_mul (hPK y) (abs_kineticCorrector_le b a x y) (abs_nonneg _)
          ((abs_nonneg _).trans (hPK y))
    _ ≤ (K * (1 + ‖y‖) ^ m) * ((1 + ‖y‖) ^ 2 * (‖∇ a x‖
        + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|))) := by
        have := (abs_nonneg _).trans (hPK y)
        gcongr
    _ = _ := by ring

/-- `∫ yₘ g[a] M dy = −(∇ₓ a + c a)ₘ`: the coordinates of the flux of the corrector. -/
private theorem integral_coord_mul_kineticCorrector_mul_maxwellian (b : Vec n → Vec n)
    (a : Vec n → ℝ) (x : Vec n) (m : Fin n) :
    ∫ y, y m * kineticCorrector b a (∇ a) (x, y) * maxwellian y =
      -(∇ a x + a x • acceleration b x) m := by
  have hint (k : Fin n) : Integrable fun y : Vec n =>
      ((maxwellian y * kineticCorrector b a (∇ a) (x, y)) • y) k :=
    (integrable_mul_kineticCorrector_mul_maxwellian b a x (P := fun y => y k) (by fun_prop)
      fun y => abs_coord_le_one_add y k).congr (ae_of_all _ fun y => by
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring)
  have h := congrArg (fun v : Vec n => v m)
    (integral_maxwellian_mul_kineticCorrector_smul b a (∇ a) x)
  simp only at h
  rw [eval_integral_piLp hint m, PiLp.neg_apply] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Smoothness of the corrector and the domination premise of `eq:T-projection` -/

/-- The corrector `g[a]` of a smooth density is smooth in `(x, y)`. -/
private theorem contDiff_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (kineticCorrector b a (∇ a)) := by
  have hDa : ContDiff ℝ ∞ (fderiv ℝ a) := (contDiff_infty_iff_fderiv.1 ha).2
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have e : kineticCorrector b a (∇ a) = fun p => -fderiv ℝ a p.1 p.2 - a p.1 *
      (⟪p.2, acceleration b p.1⟫ + 1 / 2 * (⟪p.2, fderiv ℝ b p.1 p.2⟫ - divergence b p.1)) :=
    funext fun p => kineticCorrector_eq b a p.1 p.2
  rw [e]
  exact ((hDa.comp contDiff_fst).clm_apply contDiff_snd).neg.sub ((ha.comp contDiff_fst).mul
    ((contDiff_snd.inner ℝ ((contDiff_acceleration hb).comp contDiff_fst)).add
      (contDiff_const.mul ((contDiff_snd.inner ℝ ((hDb.comp contDiff_fst).clm_apply
        contDiff_snd)).sub ((contDiff_divergence hb).comp contDiff_fst)))))

/-- On the product, `|D f(x, y)| ≤ |∇ₓ f(x, y)| + |∇_y f(x, y)|`. -/
private theorem norm_fderiv_le_add {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (x y : Vec n) :
    ‖fderiv ℝ f (x, y)‖ ≤ ‖∇ (fun x' => f (x', y)) x‖ + ‖∇ (fun y' => f (x, y')) y‖ := by
  set L := fderiv ℝ f (x, y)
  have h₁ : HasFDerivAt (fun x' => f (x', y)) (L.comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)))
      x := (hf (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  have h₂ : HasFDerivAt (fun y' => f (x, y')) (L.comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)))
      y := (hf (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  rw [norm_gradient_eq, norm_gradient_eq, h₁.fderiv, h₂.fderiv]
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : L v = L.comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) v.1
      + L.comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) v.2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  rw [hv]
  calc _ ≤ ‖L.comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))‖ * ‖v.1‖
        + ‖L.comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖ * ‖v.2‖ :=
        (norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ ‖L.comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))‖ * ‖v‖
        + ‖L.comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖ * ‖v‖ := by
        gcongr
        exacts [norm_fst_le v, norm_snd_le v]
    _ = _ := by ring

/-- The premise `hf_dom` of `eq:T-projection` and `eq:T-first-moment` for `f = g[u]`, with
`G(y) = K (1 + |y|)²`: from the pointwise bounds of the corrector and the boundedness of `u`, `∇ₓ u`
and `D²ₓ u` for a smooth periodic `u`. -/
private theorem exists_norm_iteratedFDeriv_kineticCorrector_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu_per : IsPeriodic u) :
    ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k (kineticCorrector b u (∇ u)) (x, y)‖ ≤ G y := by
  obtain ⟨C, hC0, hC⟩ := exists_kineticCorrector_pointwise_le hb hb_per
  obtain ⟨M₀, hM₀⟩ := hu_per.exists_norm_le hu.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (isPeriodic_gradient hu_per).exists_norm_le (continuous_gradient (hu.of_le (by simp)))
  obtain ⟨M₂, -, hM₂⟩ := hu_per.exists_norm_iteratedFDeriv_le hu 2
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hg := contDiff_kineticCorrector hb hu
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  intro k hk
  refine ⟨fun y => C * (2 * M₀ + 2 * M₁ + M₂) * (1 + ‖y‖) ^ 2, fun N => ?_, fun x y => ?_⟩
  · exact ((integrable_one_add_norm_pow_mul_maxwellian (N + 2)).const_mul
      (C * (2 * M₀ + 2 * M₁ + M₂))).congr (ae_of_all _ fun y => by ring)
  · obtain ⟨h₀, h₁, h₂⟩ := hC u hu2 x y
    have hy := norm_nonneg y
    have hT₁ : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    have hT₂ : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    have hu0 : |u x| ≤ M₀ := (Real.norm_eq_abs _).symm.trans_le (hM₀ x)
    have hu1 := hM₁ x
    have hu2' := hM₂ x
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      calc _ ≤ C * (1 + ‖y‖ ^ 2) * (|u x| + ‖∇ u x‖) := h₀
        _ ≤ C * (1 + ‖y‖) ^ 2 * (M₀ + M₁) := by gcongr
        _ ≤ C * (1 + ‖y‖) ^ 2 * (2 * M₀ + 2 * M₁ + M₂) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 (by positivity))
        _ = _ := by ring
    · rw [norm_iteratedFDeriv_one]
      calc _ ≤ _ := norm_fderiv_le_add (hg.differentiable (by simp)) x y
        _ ≤ C * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 u x‖ + ‖∇ u x‖ + |u x|)
            + C * (1 + ‖y‖) * (|u x| + ‖∇ u x‖) := add_le_add h₂ h₁
        _ ≤ C * (1 + ‖y‖) ^ 2 * (M₂ + M₁ + M₀) + C * (1 + ‖y‖) ^ 2 * (M₀ + M₁) := by gcongr
        _ = _ := by ring

/-! ### The transported corrector at a fixed point -/

/-- For a `C¹` function on the product, `y ↦ ∇ₓ f(x, y)` is continuous. -/
private theorem continuous_gradient_fst {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Vec n) : Continuous fun y => ∇ (fun x' => f (x', y)) x := by
  have h (y : Vec n) : HasFDerivAt (fun x' => f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
    ((hf.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  have e : (fun y => ∇ (fun x' => f (x', y)) x) = fun y =>
      (InnerProductSpace.toDual ℝ (Vec n)).symm
        ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) :=
    funext fun y => by rw [gradient, (h y).fderiv]
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const)

/-- For a `C¹` function on the product, `y ↦ ∇_y f(x, y)` is continuous. -/
private theorem continuous_gradient_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Vec n) : Continuous fun y => ∇ (fun y' => f (x, y')) y := by
  have h (y : Vec n) : HasFDerivAt (fun y' => f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
    ((hf.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have e : (fun y => ∇ (fun y' => f (x, y')) y) = fun y =>
      (InnerProductSpace.toDual ℝ (Vec n)).symm
        ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) :=
    funext fun y => by rw [gradient, (h y).fderiv]
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const)

/-- At a fixed `x`, `|g[a]|`, `|∇ₓ g[a]|` and `|∇_y g[a]|` grow at most like `(1 + |y|)²`,
`(1 + |y|)²` and `1 + |y|`. No periodicity is assumed. -/
private theorem exists_kineticCorrector_fiber_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) (x : Vec n) :
    ∃ K, 0 ≤ K ∧ ∀ y, |kineticCorrector b a (∇ a) (x, y)| ≤ K * (1 + ‖y‖) ^ 2 ∧
      ‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖ ≤ K * (1 + ‖y‖) ^ 2 ∧
      ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖ ≤ K * (1 + ‖y‖) := by
  have hK₀ : 0 ≤ ‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|) := by
    positivity
  have hK₁ : 0 ≤ ‖fderiv ℝ (fderiv ℝ a) x‖
      + |a x| * (‖fderiv ℝ (acceleration b) x‖ + ‖fderiv ℝ (fderiv ℝ b) x‖
        + ‖fderiv ℝ (divergence b) x‖)
      + ‖∇ a x‖ * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|) := by positivity
  have hK₂ : 0 ≤ ‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖) := by positivity
  refine ⟨_, add_nonneg (add_nonneg hK₀ hK₁) hK₂, fun y => ⟨?_, ?_, ?_⟩⟩
  · have hy : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    calc _ ≤ _ := abs_kineticCorrector_le b a x y
      _ ≤ (‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|))
          * (1 + ‖y‖) ^ 2 := by rw [mul_comm]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hy : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    calc _ ≤ _ := norm_gradient_kineticCorrector_fst_le hb ha x y
      _ ≤ (‖fderiv ℝ (fderiv ℝ a) x‖
          + |a x| * (‖fderiv ℝ (acceleration b) x‖ + ‖fderiv ℝ (fderiv ℝ b) x‖
            + ‖fderiv ℝ (divergence b) x‖)
          + ‖∇ a x‖ * (‖acceleration b x‖ + ‖fderiv ℝ b x‖ + |divergence b x|))
          * (1 + ‖y‖) ^ 2 := by rw [mul_comm]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc _ ≤ _ := norm_gradient_kineticCorrector_snd_le b a x y
      _ = (‖∇ a x‖ + |a x| * (‖acceleration b x‖ + ‖fderiv ℝ b x‖)) * (1 + ‖y‖) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- At a fixed `x`, `𝒯 g[a](x, ·)` is continuous and grows at most like `(1 + |y|)⁴`, by
`eq:T-decomposition`. No periodicity is assumed. -/
private theorem transportOperator_kineticCorrector_fiber_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (x : Vec n) :
    Continuous (fun y => transportOperator b (kineticCorrector b a (∇ a)) (x, y)) ∧
      ∃ K, ∀ y, |transportOperator b (kineticCorrector b a (∇ a)) (x, y)| ≤ K * (1 + ‖y‖) ^ 4 := by
  have hg : ContDiff ℝ ∞ (kineticCorrector b a (∇ a)) := contDiff_kineticCorrector hb ha
  have hg1 : ContDiff ℝ 1 (kineticCorrector b a (∇ a)) := hg.of_le (by simp)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hdec : (fun y => transportOperator b (kineticCorrector b a (∇ a)) (x, y)) = fun y =>
      ⟪b x + y, ∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x⟫
        - ⟪transportCoeff b (x, y), ∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y⟫
        + transportWeight b (x, y) * kineticCorrector b a (∇ a) (x, y) :=
    funext fun y => transportOperator_eq_decomposition hb1 hg1 (x, y)
  refine ⟨?_, ?_⟩
  · rw [hdec]
    have h₁ := continuous_gradient_fst hg1 x
    have h₂ := continuous_gradient_snd hg1 x
    have h₃ : Continuous fun y => transportCoeff b (x, y) := by
      simp only [transportCoeff]
      fun_prop
    have h₄ : Continuous fun y => kineticCorrector b a (∇ a) (x, y) :=
      continuous_kineticCorrector b a (∇ a) x
    simp only [transportWeight]
    fun_prop
  · obtain ⟨K, hK0, hK⟩ := exists_kineticCorrector_fiber_le hb (ha.of_le (by simp)) x
    refine ⟨(1 + ‖b x‖) * (1 + 2 * ‖fderiv ℝ b x‖) * K, fun y => ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := hK y
    have hy := norm_nonneg y
    have hbx := norm_nonneg (b x)
    have hD := norm_nonneg (fderiv ℝ b x)
    have hT : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right hy
    have hv : ‖b x + y‖ ≤ (1 + ‖b x‖) * (1 + ‖y‖) :=
      (norm_add_le _ _).trans (by nlinarith)
    have hB : ‖transportCoeff b (x, y)‖ ≤ ‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖)) :=
      ((fderiv ℝ b x).le_opNorm _).trans (by gcongr)
    have hW : |transportWeight b (x, y)| ≤
        (1 + ‖y‖) * (‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖))) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (by linarith) hB (norm_nonneg _) (by linarith))
    rw [transportOperator_eq_decomposition hb1 hg1 (x, y)]
    calc _ ≤ |⟪b x + y, ∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x⟫|
          + |⟪transportCoeff b (x, y), ∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y⟫|
          + |transportWeight b (x, y) * kineticCorrector b a (∇ a) (x, y)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ ‖b x + y‖ * ‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖
          + ‖transportCoeff b (x, y)‖ * ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖
          + |transportWeight b (x, y)| * |kineticCorrector b a (∇ a) (x, y)| := by
          rw [abs_mul]
          gcongr <;> exact abs_real_inner_le_norm _ _
      _ ≤ (1 + ‖b x‖) * (1 + ‖y‖) * (K * (1 + ‖y‖) ^ 2)
          + ‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖)) * (K * (1 + ‖y‖))
          + (1 + ‖y‖) * (‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖))) * (K * (1 + ‖y‖) ^ 2) := by
          gcongr
      _ = (1 + ‖b x‖) * K * ((1 + ‖y‖) ^ 3 + ‖fderiv ℝ b x‖ * (1 + ‖y‖) ^ 2
          + ‖fderiv ℝ b x‖ * (1 + ‖y‖) ^ 4) := by ring
      _ ≤ (1 + ‖b x‖) * K * ((1 + ‖y‖) ^ 4 + ‖fderiv ℝ b x‖ * (1 + ‖y‖) ^ 4
          + ‖fderiv ℝ b x‖ * (1 + ‖y‖) ^ 4) := by
          gcongr <;> first | exact hT | norm_num
      _ = _ := by ring

/-- At a fixed `x`, `P 𝒯 g[a](x, ·) M` is integrable when `P` is continuous and of polynomial
growth. No periodicity is assumed. -/
private theorem integrable_mul_transportOperator_mul_maxwellian {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (x : Vec n) {P : Vec n → ℝ}
    (hP : Continuous P) {m : ℕ} (hPm : ∀ y, |P y| ≤ 1 * (1 + ‖y‖) ^ m) :
    Integrable fun y =>
      P y * transportOperator b (kineticCorrector b a (∇ a)) (x, y) * maxwellian y := by
  obtain ⟨hc, K, hK⟩ := transportOperator_kineticCorrector_fiber_le hb ha x
  refine integrable_mul_maxwellian_of_le (K := K) (m := m + 4) (hP.mul hc) fun y => ?_
  rw [abs_mul]
  calc |P y| * |transportOperator b (kineticCorrector b a (∇ a)) (x, y)|
      ≤ (1 * (1 + ‖y‖) ^ m) * (K * (1 + ‖y‖) ^ 4) :=
        mul_le_mul (hPm y) (hK y) (abs_nonneg _) (by positivity)
    _ = K * (1 + ‖y‖) ^ (m + 4) := by ring

/-! ### The flux of the corrector -/

/-- `M` is integrable. -/
private theorem integrable_maxwellian' : Integrable (maxwellian : Vec n → ℝ) :=
  (integrable_one_add_norm_pow_mul_maxwellian 0).congr (ae_of_all _ fun y => by simp)

/-- `g[a](x, ·) M` is integrable. -/
private theorem integrable_kineticCorrector_mul_maxwellian (b : Vec n → Vec n) (a : Vec n → ℝ)
    (x : Vec n) : Integrable fun y => kineticCorrector b a (∇ a) (x, y) * maxwellian y :=
  (integrable_mul_kineticCorrector_mul_maxwellian b a x (P := fun _ => 1) continuous_const
    (K := 1) (m := 0) fun y => by simp).congr (ae_of_all _ fun y => by simp)

/-- `∫ g[a] M (b + y) dy = −(∇ₓ a + c a)`, by `Π g[a] = 0` and `∫ y M g[a] dy = −(∇ₓ a + c a)`
(`eq:g-corrector-moments`). -/
private theorem integral_kineticCorrector_mul_maxwellian_smul (b : Vec n → Vec n)
    (a : Vec n → ℝ) (x : Vec n) :
    ∫ y, (kineticCorrector b a (∇ a) (x, y) * maxwellian y) • (b x + y) =
      -(∇ a x + a x • acceleration b x) := by
  have h₁ : Integrable fun y => (kineticCorrector b a (∇ a) (x, y) * maxwellian y) • b x :=
    (integrable_kineticCorrector_mul_maxwellian b a x).smul_const _
  have h₂ : Integrable fun y => (kineticCorrector b a (∇ a) (x, y) * maxwellian y) • y :=
    Integrable.of_eval_piLp fun k =>
      (integrable_mul_kineticCorrector_mul_maxwellian b a x (P := fun y => y k) (by fun_prop)
        fun y => abs_coord_le_one_add y k).congr (ae_of_all _ fun y => by
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring)
  have h0 : ∫ y, kineticCorrector b a (∇ a) (x, y) * maxwellian y = 0 :=
    maxwellianProjection_kineticCorrector b a (∇ a) x
  have e : (fun y => (kineticCorrector b a (∇ a) (x, y) * maxwellian y) • y) =
      fun y => (maxwellian y * kineticCorrector b a (∇ a) (x, y)) • y :=
    funext fun y => by rw [mul_comm]
  simp_rw [smul_add]
  rw [integral_add h₁ h₂, integral_smul_const, h0, zero_smul, zero_add, e,
    integral_maxwellian_mul_kineticCorrector_smul]

/-- `∇ₓ·(−F) = −∇ₓ·F`. -/
private theorem divergence_neg (F : Vec n → Vec n) (x : Vec n) :
    divergence (fun x' => -F x') x = -divergence F x := by
  simp [divergence, Finset.sum_neg_distrib]

/-! ## The zeroth moments -/

/-- **The Gaussian average of the transported corrector** (graph node
`prop:stationary-profile#residual-mean-zero`; proof of `prop:stationary-profile`,
l.1574–1578): `Π 𝒯 g[u] = −∇ₓ·(∇ₓ u + c u) = −G u`, for a smooth periodic `u`. -/
theorem maxwellianProjection_transportOperator_kineticCorrector {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u) (x : Vec n) :
    maxwellianProjection (transportOperator b (kineticCorrector b u (∇ u))) x =
      -diffusionOperator b u x := by
  rw [maxwellianProjection_transportOperator (hb.of_le (by simp)) hb_div
    ((contDiff_kineticCorrector hb hu).of_le (by simp))
    (exists_norm_iteratedFDeriv_kineticCorrector_le hb hb_per hu hu_per) x]
  simp_rw [integral_kineticCorrector_mul_maxwellian_smul b u]
  rw [divergence_neg, diffusionOperator]

/-- **The residual has zero Gaussian average** (graph node
`prop:stationary-profile#residual-mean-zero`; `eq:stationary-profile-residual`, l.1545; proof
l.1574–1580): `Π R = 0` for `R = G u + 𝒯 g[u]` and a smooth periodic `u`. -/
theorem maxwellianProjection_stationaryResidual {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u) (x : Vec n) :
    maxwellianProjection (stationaryResidual b u) x = 0 := by
  have hT := maxwellianProjection_transportOperator_kineticCorrector hb hb_per hb_div hu hu_per x
  have h₁ : Integrable fun y => diffusionOperator b u x * maxwellian y :=
    (integrable_maxwellian' (n := n)).const_mul _
  have h₂ := integrable_mul_transportOperator_mul_maxwellian hb hu x (P := fun _ => 1)
    continuous_const (m := 0) fun y => by simp
  simp only [maxwellianProjection, stationaryResidual] at hT ⊢
  have e : (fun y => (diffusionOperator b u x
      + transportOperator b (kineticCorrector b u (∇ u)) (x, y)) * maxwellian y) =
      fun y => diffusionOperator b u x * maxwellian y
        + 1 * transportOperator b (kineticCorrector b u (∇ u)) (x, y) * maxwellian y :=
    funext fun y => by ring
  rw [e, integral_add h₁ h₂, integral_const_mul, integral_maxwellian]
  simp only [one_mul] at hT ⊢
  rw [hT]
  ring

/-! ## The first moments -/

/-- **The first moment of `G u` vanishes** (graph node
`lem:stationary-residual-first-moment#moment-formula`; proof of
`lem:stationary-residual-first-moment`, l.3465–3470): `G u` does not depend on `y`, so
`Π (yᵢ G u) = 0`. -/
theorem maxwellianProjection_coord_mul_diffusionOperator (b : Vec n → Vec n) (u : Vec n → ℝ)
    (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun q => q.2 i * diffusionOperator b u q.1) x = 0 := by
  have e : (fun y : Vec n => y i * diffusionOperator b u x * maxwellian y) =
      fun y => diffusionOperator b u x * (y i * maxwellian y) := funext fun y => by ring
  simp only [maxwellianProjection]
  rw [e, integral_const_mul, integral_coord_mul_maxwellian, mul_zero]

/-- **The first moment of the residual is that of `𝒯 g[u]`** (graph node
`lem:stationary-residual-first-moment#moment-formula`; l.3465–3470): for a smooth `u`,
`Π (yᵢ R) = Π (yᵢ 𝒯 g[u])`, where `R = G u + 𝒯 g[u]`. -/
theorem maxwellianProjection_coord_mul_stationaryResidual {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun q => q.2 i * stationaryResidual b u q) x =
      maxwellianProjection
        (fun q => q.2 i * transportOperator b (kineticCorrector b u (∇ u)) q) x := by
  have h₁ : Integrable fun y : Vec n => y i * diffusionOperator b u x * maxwellian y :=
    integrable_mul_maxwellian_of_le (F := fun y : Vec n => y i * diffusionOperator b u x)
      (by fun_prop) (K := |diffusionOperator b u x|) (m := 1) fun y => by
        rw [abs_mul, mul_comm]
        have h := abs_coord_le_one_add y i
        rw [one_mul] at h
        exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have h₂ := integrable_mul_transportOperator_mul_maxwellian hb hu x (P := fun y : Vec n => y i)
    (by fun_prop) fun y => abs_coord_le_one_add y i
  have h0 := maxwellianProjection_coord_mul_diffusionOperator b u i x
  simp only [maxwellianProjection, stationaryResidual] at h0 ⊢
  have e : (fun y : Vec n => y i * (diffusionOperator b u x
      + transportOperator b (kineticCorrector b u (∇ u)) (x, y)) * maxwellian y) =
      fun y => y i * diffusionOperator b u x * maxwellian y
        + y i * transportOperator b (kineticCorrector b u (∇ u)) (x, y) * maxwellian y :=
    funext fun y => by ring
  rw [e, integral_add h₁ h₂, h0, zero_add]

/-! ### The first-moment formula -/

/-- The strain-rate entries of a smooth drift are differentiable. -/
private theorem differentiable_strainRate {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (i j : Fin n) : Differentiable ℝ fun x => strainRate b x i j := by
  have hDb : Differentiable ℝ (fderiv ℝ b) :=
    ((contDiff_infty_iff_fderiv.1 hb).2).differentiable (by simp)
  have hJ (k l : Fin n) : Differentiable ℝ fun x => jacobianEntry b x k l :=
    differentiable_euclidean.1 (hDb.clm_apply (differentiable_const _)) k
  have e : (fun x => strainRate b x i j) =
      fun x => (1 / 2 : ℝ) * (jacobianEntry b x i j + jacobianEntry b x j i) :=
    funext fun x => by
      simp only [strainRate]
      ring
  rw [e]
  exact ((hJ i j).fun_add (hJ j i)).const_mul _

/-- The coordinates of `x ↦ ∫ yᵢ g[a] M (b + y) dy`: `−αᵢ bₘ − a Sᵢₘ`, where `α = ∇ₓ a + c a`,
by `∫ yᵢ M g[a] dy = −αᵢ` and `∫ yᵢ yₘ M g[a] dy = −a Sᵢₘ` (`eq:g-corrector-moments`). -/
private theorem integral_coord_mul_kineticCorrector_smul_apply (b : Vec n → Vec n)
    (a : Vec n → ℝ) (i : Fin n) (x : Vec n) (m : Fin n) :
    (∫ y, (y i * kineticCorrector b a (∇ a) (x, y) * maxwellian y) • (b x + y)) m =
      -((∇ a x + a x • acceleration b x) i * b x m) - a x * strainRate b x i m := by
  have hint (k : Fin n) : Integrable fun y : Vec n =>
      ((y i * kineticCorrector b a (∇ a) (x, y) * maxwellian y) • (b x + y)) k := by
    refine (integrable_mul_kineticCorrector_mul_maxwellian b a x
      (P := fun y : Vec n => y i * (b x k + y k)) (by fun_prop) (K := 1 + |b x k|) (m := 2)
      fun y => ?_).congr (ae_of_all _ fun y => ?_)
    · have hi := abs_coord_le_one_add y i
      have hk := abs_coord_le_one_add y k
      rw [one_mul, pow_one] at hi hk
      rw [abs_mul]
      calc |y i| * |b x k + y k| ≤ (1 + ‖y‖) * ((1 + |b x k|) * (1 + ‖y‖)) := by
            gcongr
            refine (abs_add_le _ _).trans ?_
            nlinarith [abs_nonneg (b x k), norm_nonneg y]
        _ = (1 + |b x k|) * (1 + ‖y‖) ^ 2 := by ring
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
  have h₁ : Integrable fun y : Vec n =>
      y i * kineticCorrector b a (∇ a) (x, y) * maxwellian y * b x m :=
    (integrable_mul_kineticCorrector_mul_maxwellian b a x (P := fun y : Vec n => y i)
      (by fun_prop) fun y => abs_coord_le_one_add y i).mul_const _
  have h₂ : Integrable fun y : Vec n =>
      y i * y m * maxwellian y * kineticCorrector b a (∇ a) (x, y) := by
    refine (integrable_mul_kineticCorrector_mul_maxwellian b a x
      (P := fun y : Vec n => y i * y m) (by fun_prop) (K := 1) (m := 2)
      fun y => ?_).congr (ae_of_all _ fun y => by ring)
    have hi := abs_coord_le_one_add y i
    have hm := abs_coord_le_one_add y m
    rw [one_mul, pow_one] at hi hm
    rw [abs_mul, one_mul, sq]
    exact mul_le_mul hi hm (abs_nonneg _) (by positivity)
  have e : (fun y : Vec n =>
      ((y i * kineticCorrector b a (∇ a) (x, y) * maxwellian y) • (b x + y)) m) =
      fun y => y i * kineticCorrector b a (∇ a) (x, y) * maxwellian y * b x m
        + y i * y m * maxwellian y * kineticCorrector b a (∇ a) (x, y) :=
    funext fun y => by
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
  rw [eval_integral_piLp hint m, e, integral_add h₁ h₂, integral_mul_const,
    integral_coord_mul_kineticCorrector_mul_maxwellian,
    integral_coord_mul_coord_mul_maxwellian_mul_kineticCorrector]
  ring

/-- `∇ₓ·∫ yᵢ g[a] M (b + y) dy = −b·∇ₓ αᵢ − ∑ₘ ∂ₘ(a Sᵢₘ)`, where `α = ∇ₓ a + c a`: the
divergence of `−αᵢ b` is `−b·∇ₓ αᵢ`, since `∇ₓ·b = 0`. -/
private theorem divergence_integral_coord_mul_kineticCorrector_smul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {a : Vec n → ℝ}
    (ha : ContDiff ℝ ∞ a) (i : Fin n) (x : Vec n) :
    divergence (fun x' => ∫ y, (y i * kineticCorrector b a (∇ a) (x', y) * maxwellian y) •
        (b x' + y)) x =
      -⟪b x, ∇ (fun x' => (∇ a x' + a x' • acceleration b x') i) x⟫
        - ∑ m, fderiv ℝ (fun x' => a x' * strainRate b x' i m) x (EuclideanSpace.single m 1) := by
  set F : Vec n → Vec n := fun x' =>
    ∫ y, (y i * kineticCorrector b a (∇ a) (x', y) * maxwellian y) • (b x' + y)
  set α : Vec n → ℝ := fun x' => (∇ a x' + a x' • acceleration b x') i
  have hF (m : Fin n) :
      (fun x' => F x' m) = fun x' => -(α x' * b x' m) - a x' * strainRate b x' i m :=
    funext fun x' => integral_coord_mul_kineticCorrector_smul_apply b a i x' m
  have hα : Differentiable ℝ α := differentiable_euclidean.1
    (((contDiff_gradient ha).add (ha.smul (contDiff_acceleration hb))).differentiable
      (by simp)) i
  have hbd : Differentiable ℝ b := hb.differentiable (by simp)
  have hbm (m : Fin n) : Differentiable ℝ fun x' => b x' m := differentiable_euclidean.1 hbd m
  have hS (m : Fin n) : Differentiable ℝ fun x' => a x' * strainRate b x' i m :=
    (ha.differentiable (by simp)).mul (differentiable_strainRate hb i m)
  have hFd : DifferentiableAt ℝ F x := differentiableAt_euclidean.2 fun m => by
    rw [hF m]
    exact ((hα x).mul (hbm m x)).neg.sub (hS m x)
  have hcoord (G : Vec n → Vec n) (hG : DifferentiableAt ℝ G x) (m : Fin n) :
      fderiv ℝ G x (EuclideanSpace.single m 1) m =
        fderiv ℝ (fun x' => G x' m) x (EuclideanSpace.single m 1) := by
    rw [(hasFDerivAt_coord hG.hasFDerivAt m).fderiv]
    rfl
  have hderiv (m : Fin n) : fderiv ℝ (fun x' => F x' m) x (EuclideanSpace.single m 1) =
      -(α x * fderiv ℝ (fun x' => b x' m) x (EuclideanSpace.single m 1)
        + b x m * fderiv ℝ α x (EuclideanSpace.single m 1))
      - fderiv ℝ (fun x' => a x' * strainRate b x' i m) x (EuclideanSpace.single m 1) := by
    rw [hF m, ((((hα x).hasFDerivAt.fun_mul (hbm m x).hasFDerivAt).fun_neg).fun_sub
      (hS m x).hasFDerivAt).fderiv]
    simp
  have hdivb : ∑ m, fderiv ℝ (fun x' => b x' m) x (EuclideanSpace.single m 1) = 0 :=
    (Finset.sum_congr rfl fun m _ => (hcoord b (hbd x) m).symm).trans (hb_div x)
  have hinner : ⟪b x, ∇ α x⟫ = ∑ m, b x m * fderiv ℝ α x (EuclideanSpace.single m 1) := by
    simp only [inner_eq_sum, gradient_apply]
  rw [divergence, Finset.sum_congr rfl fun m _ => (hcoord F hFd m).trans (hderiv m)]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hdivb, hinner]
  ring

/-- `Π (𝓑ᵢ g[a]) = −∑ₘ Aᵢₘ αₘ`, where `α = ∇ₓ a + c a`: `𝓑 = c + A y`, `Π g[a] = 0` and
`∫ yₘ M g[a] dy = −αₘ`. -/
private theorem maxwellianProjection_transportCoeff_mul_kineticCorrector (b : Vec n → Vec n)
    (a : Vec n → ℝ) (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun q => transportCoeff b q i * kineticCorrector b a (∇ a) q) x =
      -∑ m, jacobianEntry b x i m * (∇ a x + a x • acceleration b x) m := by
  have hB (y : Vec n) :
      transportCoeff b (x, y) i = acceleration b x i + ∑ m, y m * jacobianEntry b x i m := by
    simp only [transportCoeff]
    rw [map_add, PiLp.add_apply, fderiv_apply_coord b x y i]
    rfl
  have h₁ : Integrable fun y =>
      acceleration b x i * (kineticCorrector b a (∇ a) (x, y) * maxwellian y) :=
    (integrable_kineticCorrector_mul_maxwellian b a x).const_mul _
  have h₂ (m : Fin n) : Integrable fun y : Vec n =>
      jacobianEntry b x i m * (y m * kineticCorrector b a (∇ a) (x, y) * maxwellian y) :=
    (integrable_mul_kineticCorrector_mul_maxwellian b a x (P := fun y : Vec n => y m)
      (by fun_prop) fun y => abs_coord_le_one_add y m).const_mul _
  have e : (fun y : Vec n =>
      transportCoeff b (x, y) i * kineticCorrector b a (∇ a) (x, y) * maxwellian y) =
      fun y => acceleration b x i * (kineticCorrector b a (∇ a) (x, y) * maxwellian y)
        + ∑ m, jacobianEntry b x i m * (y m * kineticCorrector b a (∇ a) (x, y) * maxwellian y) :=
    funext fun y => by
      rw [hB, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun m _ => by ring
  have h0 : ∫ y, kineticCorrector b a (∇ a) (x, y) * maxwellian y = 0 :=
    maxwellianProjection_kineticCorrector b a (∇ a) x
  simp only [maxwellianProjection]
  rw [e, integral_add h₁ (integrable_finsetSum _ fun m _ => h₂ m), integral_const_mul, h0,
    mul_zero, zero_add, integral_finsetSum _ fun m _ => h₂ m]
  simp only [integral_const_mul, integral_coord_mul_kineticCorrector_mul_maxwellian, mul_neg,
    Finset.sum_neg_distrib]

/-- **The first-moment formula** (graph node `lem:stationary-residual-first-moment#moment-formula`;
`eq:first-moment-Tg-formula`, l.3472–3485): for a smooth periodic `u`, with `A_{im} = ∂ₘ bᵢ`, `S`
the strain rate and `α = ∇ₓ u + c u`,
`Π (yᵢ 𝒯 g[u]) = −(b·∇ₓ) αᵢ − ∑ₘ ∂ₘ(u S_{im}) − ∑ₘ A_{im} αₘ`. -/
theorem maxwellianProjection_coord_mul_transportOperator_kineticCorrector
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu_per : IsPeriodic u) (i : Fin n) (x : Vec n) :
    maxwellianProjection
        (fun q => q.2 i * transportOperator b (kineticCorrector b u (∇ u)) q) x =
      -⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫
        - ∑ m, fderiv ℝ (fun x' => u x' * strainRate b x' i m) x (EuclideanSpace.single m 1)
        - ∑ m, jacobianEntry b x i m * (∇ u x + u x • acceleration b x) m := by
  rw [maxwellianProjection_coord_mul_transportOperator (hb.of_le (by simp)) hb_div
    ((contDiff_kineticCorrector hb hu).of_le (by simp))
    (exists_norm_iteratedFDeriv_kineticCorrector_le hb hb_per hu hu_per) i x,
    divergence_integral_coord_mul_kineticCorrector_smul hb hb_div hu i x,
    maxwellianProjection_transportCoeff_mul_kineticCorrector b u i x]
  ring

end StationaryKFP
