/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Approximation.CorrectorPointwise
import StationaryKFP.Approximation.ProjectionSplit
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1

/-!
# The residual is bounded by the `H²` norm

This module formalizes the graph node `lem:stationary-residual-bound#by-H2` of
`main-ndim-projection.tex` (commit `1f1676f`, proof of `lem:stationary-residual-bound`,
l.3304–3367): the residual `R = G a + 𝒯 g[a]` (`stationaryResidual`) of a smooth periodic density
`a` satisfies `‖R‖²_𝓗 ≤ C ‖a‖²_{H²}` (`eq:stationary-residual-by-u-H2`), with a constant `C` that
depends only on `n` and on the smooth periodic drift `b`. The steps follow the source:

- `exists_abs_transportOperator_le` (l.3304–3310): by `eq:T-decomposition`
  (`transportOperator_eq_decomposition`), `𝒯 f = (b + y)·∇ₓ f − 𝓑·∇_y f + W f`, and the
  coefficients satisfy `|b + y| + |𝓑| ≤ C (1 + |y|)` and `|W| ≤ C (1 + |y|)²` (`eq:B-W-bounds`
  at order `0`, and the sup bound of `b`). So
  `|𝒯 f| ≤ C ((1 + |y|)(|∇ₓ f| + |∇_y f|) + (1 + |y|)² |f|)` for every `C¹` function `f`.
- `exists_transportOperator_kineticCorrector_pointwise_le` (`eq:Tg-stationary-pointwise`,
  l.3311–3322): with the pointwise corrector bounds (`exists_kineticCorrector_pointwise_le`),
  `|𝒯 g[a]| ≤ C (1 + |y|⁴)(|D²ₓ a| + |∇ₓ a| + |a|)` for every `C²` density `a`.
- `exists_integral_transportOperator_kineticCorrector_sq_le` (`eq:Tg-stationary-H-bound`,
  l.3323–3337): squaring and integrating against `M(y) dx dy`, with the finite Gaussian moment
  `∫ (1 + |y|)⁸ M dy`, gives `‖𝒯 g[a]‖²_𝓗 ≤ C (‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²})`.
- `exists_integral_diffusionOperator_sq_le` (`eq:G-stationary-H-bound`, l.3339–3358):
  `G a = Δₓ a + c·∇ₓ a + (∇ₓ·c) a`, where `c` and `∇ₓ·c` are bounded and `|Δₓ a| ≤ n |D²ₓ a|`;
  and `‖G a‖_𝓗 = ‖G a‖_{L²}`, since `G a` does not depend on `y` and `M(y) dy` is a probability
  measure (`integral_fun_fst_gaussianPhaseMeasure`).
- `exists_integral_stationaryResidual_sq_le` (`eq:stationary-residual-by-u-H2`, l.3360–3367):
  `|R| ≤ |G a| + |𝒯 g[a]| ≤ C (1 + |y|⁴)(|D²ₓ a| + |∇ₓ a| + |a|)`, squared and integrated.

The norms are `‖f‖²_𝓗 = ∫ f² ∂gaussianPhaseMeasure` and
`‖a‖²_{H²} = ‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²}` over `𝕋ⁿ` (`torusVolume`), with the
operator norm of `iteratedFDeriv ℝ 2 a x`. The integrals are Bochner integrals; each inequality
between integrals is proved against a majorant whose integrability is proved: a continuous
function of `x` times a Gaussian moment in `y`, integrated with `M(y) dx dy = dx ⊗ M(y) dy`
(`gaussianPhaseMeasure_eq_torusVolume_prod`).

The source states these bounds for the solution `u = u_ε`, and the graph's note on the node says
that the equation is not used and that the bound holds for any smooth spatial density in place of
`u_ε`. The targets are proved so, for every smooth periodic density `a` (every `C²` density for
the pointwise bound), and they are therefore stronger than the node. For a normalized solution `u`
of `eq:stationary-approx`, the smoothness and periodicity they need are part of the frozen
solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`). Nothing here uses
the equation, positivity, the Krein–Rutman theorem, the strong maximum principle, elliptic
regularity, or the existence or uniqueness of the solution.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Elementary inequalities -/

/-- `tʲ ≤ 1 + t⁴` for `t ≥ 0` and `j ≤ 4`. -/
private theorem pow_le_one_add_pow_four {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ 4) :
    t ^ j ≤ 1 + t ^ 4 := by
  rcases le_total t 1 with h | h
  · have h₁ : t ^ j ≤ 1 := pow_le_one₀ ht h
    have h₂ : 0 ≤ t ^ 4 := pow_nonneg ht 4
    linarith
  · have h₁ : t ^ j ≤ t ^ 4 := pow_le_pow_right₀ h hj
    linarith

/-- `(1 + t⁴)² ≤ (1 + t)⁸` for `t ≥ 0`. -/
private theorem one_add_pow_four_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + t ^ 4) ^ 2 ≤ (1 + t) ^ 8 := by
  have h : 1 + t ^ 4 ≤ (1 + t) ^ 4 := by
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3]
  calc (1 + t ^ 4) ^ 2 ≤ ((1 + t) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = (1 + t) ^ 8 := by ring

/-! ### Smoothness of the corrector of a `C²` density -/

/-- The gradient of a `C²` function is `C¹`. -/
private theorem contDiff_one_gradient_of_contDiff_two {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) :
    ContDiff ℝ 1 (∇ a) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp
    (ha.fderiv_right (m := 1) (by norm_num))

/-- The Jacobian entries `∂ⱼ bᵢ` of a smooth drift are smooth. -/
private theorem contDiff_jacobianEntry_of_contDiff {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (i j : Fin n) : ContDiff ℝ ∞ fun x => jacobianEntry b x i j :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
    ((contDiff_infty_iff_fderiv.1 hb).2.clm_apply
      (contDiff_const (c := EuclideanSpace.single j (1 : ℝ))))

/-- The corrector `g[a]` of a `C²` density is `C¹` in `(x, y)`: it is built from `a`, `∇ₓ a`,
`c = (D_x b) b` and `S` by sums and products with polynomials in `y`. -/
private theorem contDiff_one_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (kineticCorrector b a (∇ a)) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hc : ContDiff ℝ 1 (acceleration b) := (contDiff_acceleration hb).of_le (by simp)
  have hw : ContDiff ℝ 1 fun x => ∇ a x + a x • acceleration b x :=
    (contDiff_one_gradient_of_contDiff_two ha).add (ha1.smul hc)
  have hH (i j : Fin n) : ContDiff ℝ 1 fun y : Vec n => hermiteQuadratic y i j := by
    unfold hermiteQuadratic
    fun_prop
  have hS (i j : Fin n) : ContDiff ℝ 1 fun x => strainRate b x i j :=
    (((contDiff_jacobianEntry_of_contDiff hb i j).add
      (contDiff_jacobianEntry_of_contDiff hb j i)).div_const 2).of_le (by simp)
  exact ((ContDiff.inner ℝ contDiff_snd (hw.comp contDiff_fst)).neg).sub
    ((contDiff_const.mul (ha1.comp contDiff_fst)).mul (ContDiff.sum fun i _ => ContDiff.sum
      fun j _ => ((hH i j).comp contDiff_snd).mul ((hS i j).comp contDiff_fst)))

/-! ### The diffusion operator in nondivergence form -/

/-- `|Δ a(x)| ≤ n |D² a(x)|`. -/
private theorem abs_laplacian_le_mul_norm_iteratedFDeriv_two (a : Vec n → ℝ) (x : Vec n) :
    |Δ a x| ≤ n * ‖iteratedFDeriv ℝ 2 a x‖ := by
  have h2 : ‖iteratedFDeriv ℝ 2 a x‖ = ‖fderiv ℝ (fderiv ℝ a) x‖ := by
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := a) (x := x) (n := 1)
    rw [norm_iteratedFDeriv_one] at h
    exact h.symm
  rw [laplacian_eq_sum, h2]
  calc |∑ j, fderiv ℝ (fderiv ℝ a) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)|
      ≤ ∑ j, |fderiv ℝ (fderiv ℝ a) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ‖fderiv ℝ (fderiv ℝ a) x‖ := Finset.sum_le_sum fun j _ => by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ (fderiv ℝ a) x).le_opNorm₂ _ _).trans_eq ?_
        simp
    _ = n * ‖fderiv ℝ (fderiv ℝ a) x‖ := by simp

/-- `|∇·F(x)| ≤ n |D F(x)|`. -/
private theorem abs_divergence_le_mul_norm_fderiv (F : Vec n → Vec n) (x : Vec n) :
    |divergence F x| ≤ n * ‖fderiv ℝ F x‖ := by
  unfold divergence
  calc |∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i|
      ≤ ∑ i, |fderiv ℝ F x (EuclideanSpace.single i 1) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖fderiv ℝ F x‖ := Finset.sum_le_sum fun i _ => by
        rw [← Real.norm_eq_abs]
        refine (PiLp.norm_apply_le _ i).trans ?_
        refine ((fderiv ℝ F x).le_opNorm _).trans_eq ?_
        simp
    _ = n * ‖fderiv ℝ F x‖ := by simp

/-- `G a = Δₓ a + c·∇ₓ a + (∇ₓ·c) a` for a smooth density `a` (l.3339–3342). -/
private theorem diffusionOperator_eq_laplacian_add {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (x : Vec n) :
    diffusionOperator b a x =
      Δ a x + ⟪acceleration b x, ∇ a x⟫ + a x * divergence (acceleration b) x := by
  have hga : DifferentiableAt ℝ (∇ a) x := (contDiff_gradient ha).differentiable (by simp) x
  have had : DifferentiableAt ℝ a x := ha.differentiable (by simp) x
  have hcd : DifferentiableAt ℝ (acceleration b) x :=
    (contDiff_acceleration hb).differentiable (by simp) x
  have hsd : DifferentiableAt ℝ (fun y => a y • acceleration b y) x := had.smul hcd
  rw [diffusionOperator, divergence_add hga hsd, divergence_smul had hcd,
    laplacian_eq_divergence_gradient ha x, add_assoc]

/-- The pointwise bound `|G a(x)| ≤ K (|D²ₓ a(x)| + |∇ₓ a(x)| + |a(x)|)`, with `K` depending only
on `n` and `b`. -/
private theorem exists_abs_diffusionOperator_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → ∀ x : Vec n,
      |diffusionOperator b a x| ≤ K * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hc_per := hb_per.isPeriodic_acceleration
  obtain ⟨C₁, hC₁⟩ := hc_per.exists_norm_le hc.continuous
  obtain ⟨C₂, hC₂⟩ := hc_per.isPeriodic_fderiv.exists_norm_le (hc.continuous_fderiv (by simp))
  have h₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have h₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  refine ⟨n + C₁ + n * C₂, by positivity, fun a ha x => ?_⟩
  rw [diffusionOperator_eq_laplacian_add hb ha x]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hΔ := abs_laplacian_le_mul_norm_iteratedFDeriv_two a x
  have hi : |⟪acceleration b x, ∇ a x⟫| ≤ C₁ * ‖∇ a x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC₁ x) (norm_nonneg _))
  have hd : |divergence (acceleration b) x| ≤ n * C₂ :=
    (abs_divergence_le_mul_norm_fderiv _ x).trans (mul_le_mul_of_nonneg_left (hC₂ x) hn)
  have hD := norm_nonneg (iteratedFDeriv ℝ 2 a x)
  have hG := norm_nonneg (∇ a x)
  have hA := abs_nonneg (a x)
  calc |Δ a x + ⟪acceleration b x, ∇ a x⟫ + a x * divergence (acceleration b) x|
      ≤ |Δ a x| + |⟪acceleration b x, ∇ a x⟫| + |a x| * |divergence (acceleration b) x| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add_left (abs_add_le _ _) _
    _ ≤ n * ‖iteratedFDeriv ℝ 2 a x‖ + C₁ * ‖∇ a x‖ + |a x| * (n * C₂) := by
        gcongr
    _ ≤ (n + C₁ + n * C₂) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        nlinarith [mul_nonneg (add_nonneg h₁ (mul_nonneg hn h₂)) hD,
          mul_nonneg (add_nonneg hn (mul_nonneg hn h₂)) hG, mul_nonneg (add_nonneg hn h₁) hA]

/-! ### Integration -/

/-- A continuous function on `ℝⁿ` has a square integrable on `𝕋ⁿ`. -/
private theorem integrable_sq_torus {f : Vec n → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x ^ 2) torusVolume :=
  (memLp_torus_of_continuous hf).integrable_sq

/-- `g ∈ L¹(M dy)` when `g M ∈ L¹(dy)`. -/
private theorem integrable_gaussianVelocityMeasure_of_integrable_mul {g : Vec n → ℝ}
    (hg : Integrable fun y => g y * maxwellian y) : Integrable g gaussianVelocityMeasure := by
  rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
    measurable_ofReal_maxwellian (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hg.congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul, mul_comm]

/-- The continuous majorant `|D²ₓ a| + |∇ₓ a| + |a|` of a `C²` density. -/
private theorem continuous_norm_add_norm_add_abs {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) :
    Continuous fun x => ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| :=
  (((ha.continuous_iteratedFDeriv (by norm_num)).norm.add
    (continuous_gradient (ha.of_le (by norm_num))).norm).add ha.continuous.abs)

/-- `∫ (|D²ₓ a| + |∇ₓ a| + |a|)² ≤ 3 (‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²})` on `𝕋ⁿ`, for a
`C²` density `a`. -/
private theorem integral_sq_norm_add_norm_add_abs_le {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) :
    ∫ x, (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 ∂torusVolume ≤
      3 * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
        + ∫ x, a x ^ 2 ∂torusVolume) := by
  have i₁ : Integrable (fun x => ‖iteratedFDeriv ℝ 2 a x‖ ^ 2) torusVolume :=
    integrable_sq_torus (ha.continuous_iteratedFDeriv (by norm_num)).norm
  have i₂ : Integrable (fun x => ‖∇ a x‖ ^ 2) torusVolume :=
    integrable_sq_torus (continuous_gradient (ha.of_le (by norm_num))).norm
  have i₃ : Integrable (fun x => a x ^ 2) torusVolume := integrable_sq_torus ha.continuous
  have i₁₂ : Integrable (fun x => ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 + ‖∇ a x‖ ^ 2) torusVolume :=
    i₁.add i₂
  have i₁₂₃ : Integrable (fun x => ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 + ‖∇ a x‖ ^ 2 + a x ^ 2)
      torusVolume := i₁₂.add i₃
  rw [← integral_add i₁ i₂, ← integral_add i₁₂ i₃, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (i₁₂₃.const_mul 3)
    (ae_of_all _ fun x => ?_)
  have h := sq_abs (a x)
  simp only
  nlinarith [sq_nonneg (‖iteratedFDeriv ℝ 2 a x‖ - ‖∇ a x‖),
    sq_nonneg (‖∇ a x‖ - |a x|), sq_nonneg (‖iteratedFDeriv ℝ 2 a x‖ - |a x|)]

/-- **Squaring and integrating against `M(y) dx dy`** (l.3323–3324): if
`|h(x, y)| ≤ K (1 + |y|⁴) S(x)` with `S` continuous, then
`∫ h² M dx dy ≤ K² (∫ (1 + |y|)⁸ M dy) ∫_{𝕋ⁿ} S²`. -/
private theorem integral_sq_le_of_abs_le {h : Vec n × Vec n → ℝ} {S : Vec n → ℝ}
    (hS : Continuous S) {K : ℝ} (hh : ∀ x y, |h (x, y)| ≤ K * (1 + ‖y‖ ^ 4) * S x) :
    ∫ p, h p ^ 2 ∂gaussianPhaseMeasure ≤
      K ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) *
        ∫ x, S x ^ 2 ∂torusVolume := by
  have hG : Integrable (fun y : Vec n => K ^ 2 * (1 + ‖y‖) ^ 8) gaussianVelocityMeasure :=
    (integrable_gaussianVelocityMeasure_of_integrable_mul
      (integrable_one_add_norm_pow_mul_maxwellian 8)).const_mul _
  have hmaj := (integrable_sq_torus hS).mul_prod hG
  rw [gaussianPhaseMeasure_eq_torusVolume_prod]
  calc ∫ p, h p ^ 2 ∂torusVolume.prod gaussianVelocityMeasure
      ≤ ∫ p, S p.1 ^ 2 * (K ^ 2 * (1 + ‖p.2‖) ^ 8) ∂torusVolume.prod gaussianVelocityMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hmaj
          (ae_of_all _ fun p => ?_)
        obtain ⟨x, y⟩ := p
        have hy := norm_nonneg y
        calc h (x, y) ^ 2 = |h (x, y)| ^ 2 := (sq_abs _).symm
          _ ≤ (K * (1 + ‖y‖ ^ 4) * S x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hh x y) 2
          _ = S x ^ 2 * (K ^ 2 * (1 + ‖y‖ ^ 4) ^ 2) := by ring
          _ ≤ S x ^ 2 * (K ^ 2 * (1 + ‖y‖) ^ 8) := by
              gcongr
              exact one_add_pow_four_sq_le hy
    _ = (∫ x, S x ^ 2 ∂torusVolume) *
          ∫ y : Vec n, K ^ 2 * (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure :=
        integral_prod_mul (fun x => S x ^ 2) fun y : Vec n => K ^ 2 * (1 + ‖y‖) ^ 8
    _ = _ := by
        rw [integral_const_mul]
        ring

/-! ### The targets -/

/-- **The coefficients of `𝒯`** (graph node `lem:stationary-residual-bound#by-H2`; proof of
`lem:stationary-residual-bound`, l.3304–3310): by `eq:T-decomposition`,
`𝒯 f = (b + y)·∇ₓ f − 𝓑·∇_y f + W f`, and `eq:B-W-bounds` gives `|b + y| + |𝓑| ≤ C (1 + |y|)` and
`|W| ≤ C (1 + |y|)²`, with `C` depending only on `n` and `b`. Hence
`|𝒯 f| ≤ C ((1 + |y|)(|∇ₓ f| + |∇_y f|) + (1 + |y|)² |f|)` for every `C¹` function `f`. -/
theorem exists_abs_transportOperator_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec n × Vec n → ℝ, ContDiff ℝ 1 f → ∀ x y : Vec n,
      |transportOperator b f (x, y)| ≤
        C * ((1 + ‖y‖) * (‖∇ (fun x' => f (x', y)) x‖ + ‖∇ (fun y' => f (x, y')) y‖)
          + (1 + ‖y‖) ^ 2 * |f (x, y)|) := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  obtain ⟨B₀, hB₀⟩ := hb_per.exists_norm_le hb.continuous
  obtain ⟨C₁, hC₁⟩ := norm_iteratedFDeriv_transportCoeff_le hb hb_per 0
  obtain ⟨C₂, hC₂⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 0
  have hB : ∀ x y : Vec n, ‖transportCoeff b (x, y)‖ ≤ C₁ * (1 + ‖y‖) := fun x y => by
    simpa only [norm_iteratedFDeriv_zero] using hC₁ x y
  have hW : ∀ x y : Vec n, |transportWeight b (x, y)| ≤ C₂ * (1 + ‖y‖) ^ 2 := fun x y => by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC₂ x y
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  have hC₁0 : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (hB 0 0)
  have hC₂0 : 0 ≤ C₂ := by simpa using (abs_nonneg _).trans (hW 0 0)
  refine ⟨1 + B₀ + C₁ + C₂, by positivity, fun f hf x y => ?_⟩
  have hT := transportOperator_eq_decomposition hb1 hf (x, y)
  dsimp only at hT
  rw [hT]
  have hy := norm_nonneg y
  have hX := norm_nonneg (∇ (fun x' => f (x', y)) x)
  have hY := norm_nonneg (∇ (fun y' => f (x, y')) y)
  have hF := abs_nonneg (f (x, y))
  have h₁ : |⟪b x + y, ∇ (fun x' => f (x', y)) x⟫| ≤ (B₀ + ‖y‖) * ‖∇ (fun x' => f (x', y)) x‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add_left (hB₀ x) _)) hX)
  have h₂ : |⟪transportCoeff b (x, y), ∇ (fun y' => f (x, y')) y⟫| ≤
      C₁ * (1 + ‖y‖) * ‖∇ (fun y' => f (x, y')) y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB x y) hY)
  have h₃ : |transportWeight b (x, y) * f (x, y)| ≤ C₂ * (1 + ‖y‖) ^ 2 * |f (x, y)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hW x y) hF
  have e₁ : B₀ + ‖y‖ ≤ (1 + B₀ + C₁ + C₂) * (1 + ‖y‖) := by
    nlinarith [mul_nonneg (add_nonneg hB₀0 (add_nonneg hC₁0 hC₂0)) hy]
  calc |⟪b x + y, ∇ (fun x' => f (x', y)) x⟫
        - ⟪transportCoeff b (x, y), ∇ (fun y' => f (x, y')) y⟫
        + transportWeight b (x, y) * f (x, y)|
      ≤ |⟪b x + y, ∇ (fun x' => f (x', y)) x⟫|
        + |⟪transportCoeff b (x, y), ∇ (fun y' => f (x, y')) y⟫|
        + |transportWeight b (x, y) * f (x, y)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ (B₀ + ‖y‖) * ‖∇ (fun x' => f (x', y)) x‖
        + C₁ * (1 + ‖y‖) * ‖∇ (fun y' => f (x, y')) y‖
        + C₂ * (1 + ‖y‖) ^ 2 * |f (x, y)| := add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ (1 + B₀ + C₁ + C₂) * (1 + ‖y‖) * ‖∇ (fun x' => f (x', y)) x‖
        + (1 + B₀ + C₁ + C₂) * (1 + ‖y‖) * ‖∇ (fun y' => f (x, y')) y‖
        + (1 + B₀ + C₁ + C₂) * (1 + ‖y‖) ^ 2 * |f (x, y)| := by
        gcongr
        · linarith
        · linarith
    _ = (1 + B₀ + C₁ + C₂) * ((1 + ‖y‖) * (‖∇ (fun x' => f (x', y)) x‖
          + ‖∇ (fun y' => f (x, y')) y‖) + (1 + ‖y‖) ^ 2 * |f (x, y)|) := by ring

/-- **The pointwise bound for `𝒯 g[u]`** `eq:Tg-stationary-pointwise` (graph node
`lem:stationary-residual-bound#by-H2`, l.3311–3322): there is `C`, depending only on `n` and `b`,
such that for every `C²` density `a` and all `x`, `y`,
`|𝒯 g[a](x, y)| ≤ C (1 + |y|⁴)(|D²ₓ a(x)| + |∇ₓ a(x)| + |a(x)|)`. -/
theorem exists_transportOperator_kineticCorrector_pointwise_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ 2 a → ∀ x y : Vec n,
      |transportOperator b (kineticCorrector b a (∇ a)) (x, y)| ≤
        C * (1 + ‖y‖ ^ 4) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_transportOperator_le hb hb_per
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_kineticCorrector_pointwise_le hb hb_per
  refine ⟨16 * C₁ * C₂, by positivity, fun a ha x y => ?_⟩
  obtain ⟨hg, hgy, hgx⟩ := hC₂ a ha x y
  have hT := hC₁ _ (contDiff_one_kineticCorrector hb ha) x y
  have hy := norm_nonneg y
  have hD := norm_nonneg (iteratedFDeriv ℝ 2 a x)
  have hS : 0 ≤ ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| := by positivity
  have hA : |a x| + ‖∇ a x‖ ≤ ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| := by linarith
  have e₂ : ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖ ≤
      C₂ * (1 + ‖y‖) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
    hgy.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  have e₃ : |kineticCorrector b a (∇ a) (x, y)| ≤
      C₂ * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
    hg.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  have hP : (1 + ‖y‖) * (1 + ‖y‖ ^ 2) + (1 + ‖y‖) ^ 2 + (1 + ‖y‖) ^ 2 * (1 + ‖y‖ ^ 2) ≤
      16 * (1 + ‖y‖ ^ 4) := by
    have h₁ := pow_le_one_add_pow_four hy (j := 1) (by norm_num)
    have h₂ := pow_le_one_add_pow_four hy (j := 2) (by norm_num)
    have h₃ := pow_le_one_add_pow_four hy (j := 3) (by norm_num)
    nlinarith [pow_nonneg hy 4]
  calc |transportOperator b (kineticCorrector b a (∇ a)) (x, y)|
      ≤ C₁ * ((1 + ‖y‖) * (‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖
          + ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖)
          + (1 + ‖y‖) ^ 2 * |kineticCorrector b a (∇ a) (x, y)|) := hT
    _ ≤ C₁ * ((1 + ‖y‖) * (C₂ * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)
          + C₂ * (1 + ‖y‖) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|))
          + (1 + ‖y‖) ^ 2 * (C₂ * (1 + ‖y‖ ^ 2)
            * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|))) := by
        gcongr
    _ = C₁ * C₂ * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) *
          ((1 + ‖y‖) * (1 + ‖y‖ ^ 2) + (1 + ‖y‖) ^ 2 + (1 + ‖y‖) ^ 2 * (1 + ‖y‖ ^ 2)) := by
        ring
    _ ≤ C₁ * C₂ * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) * (16 * (1 + ‖y‖ ^ 4)) := by
        gcongr
    _ = 16 * C₁ * C₂ * (1 + ‖y‖ ^ 4) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        ring

/-- **The `𝓗` bound for `𝒯 g[u]`** `eq:Tg-stationary-H-bound` (graph node
`lem:stationary-residual-bound#by-H2`, l.3323–3337): there is `C`, depending only on `n` and `b`,
such that for every smooth periodic density `a`,
`‖𝒯 g[a]‖²_𝓗 ≤ C (‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²})`. -/
theorem exists_integral_transportOperator_kineticCorrector_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∫ p, transportOperator b (kineticCorrector b a (∇ a)) p ^ 2 ∂gaussianPhaseMeasure ≤
        C * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
  obtain ⟨C, hC0, hC⟩ := exists_transportOperator_kineticCorrector_pointwise_le hb hb_per
  have hI : 0 ≤ ∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure :=
    integral_nonneg fun y => by positivity
  refine ⟨C ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) * 3, by positivity,
    fun a ha _ => ?_⟩
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by simp)
  calc ∫ p, transportOperator b (kineticCorrector b a (∇ a)) p ^ 2 ∂gaussianPhaseMeasure
      ≤ C ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) *
          ∫ x, (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 ∂torusVolume :=
        integral_sq_le_of_abs_le (continuous_norm_add_norm_add_abs ha2) (hC a ha2)
    _ ≤ C ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) *
          (3 * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume
            + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume + ∫ x, a x ^ 2 ∂torusVolume)) := by
        gcongr
        exact integral_sq_norm_add_norm_add_abs_le ha2
    _ = _ := by ring

/-- **The bound for `G u`** `eq:G-stationary-H-bound` (graph node
`lem:stationary-residual-bound#by-H2`, l.3339–3358): `G a` does not depend on `y`, so
`‖G a‖²_𝓗 = ‖G a‖²_{L²}`; and since `G a = Δₓ a + c·∇ₓ a + (∇ₓ·c) a`, there is `C`, depending
only on `n` and `b`, such that `‖G a‖²_{L²} ≤ C (‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²})` for
every smooth periodic density `a`. -/
theorem exists_integral_diffusionOperator_sq_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∫ p, diffusionOperator b a p.1 ^ 2 ∂gaussianPhaseMeasure =
          ∫ x, diffusionOperator b a x ^ 2 ∂torusVolume ∧
        ∫ x, diffusionOperator b a x ^ 2 ∂torusVolume ≤
          C * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
            + ∫ x, a x ^ 2 ∂torusVolume) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_diffusionOperator_le hb hb_per
  refine ⟨K ^ 2 * 3, by positivity, fun a ha _ =>
    ⟨integral_fun_fst_gaussianPhaseMeasure fun x => diffusionOperator b a x ^ 2, ?_⟩⟩
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by simp)
  calc ∫ x, diffusionOperator b a x ^ 2 ∂torusVolume
      ≤ ∫ x, K ^ 2 * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 ∂torusVolume := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          ((integrable_sq_torus (continuous_norm_add_norm_add_abs ha2)).const_mul _)
          (ae_of_all _ fun x => ?_)
        calc diffusionOperator b a x ^ 2 = |diffusionOperator b a x| ^ 2 := (sq_abs _).symm
          _ ≤ (K * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hK a ha x) 2
          _ = K ^ 2 * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 := by ring
    _ = K ^ 2 * ∫ x, (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 ∂torusVolume :=
        integral_const_mul _ _
    _ ≤ K ^ 2 * (3 * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume + ∫ x, a x ^ 2 ∂torusVolume)) := by
        gcongr
        exact integral_sq_norm_add_norm_add_abs_le ha2
    _ = _ := by ring

/-- **The residual is bounded by the `H²` norm** `eq:stationary-residual-by-u-H2` (graph node
`lem:stationary-residual-bound#by-H2`, l.3360–3367): there is `C`, depending only on `n` and `b`,
such that for every smooth periodic density `a`, the residual `R = G a + 𝒯 g[a]` satisfies
`‖R‖²_𝓗 ≤ C ‖a‖²_{H²}`. For `a = u_ε` this is the bound `‖R_u^ε‖²_𝓗 ≤ C_b ‖u‖²_{H²}`. -/
theorem exists_integral_stationaryResidual_sq_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∫ p, stationaryResidual b a p ^ 2 ∂gaussianPhaseMeasure ≤
        C * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_diffusionOperator_le hb hb_per
  obtain ⟨C, hC0, hC⟩ := exists_transportOperator_kineticCorrector_pointwise_le hb hb_per
  have hI : 0 ≤ ∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure :=
    integral_nonneg fun y => by positivity
  refine ⟨(K + C) ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) * 3,
    by positivity, fun a ha _ => ?_⟩
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by simp)
  have hR : ∀ x y : Vec n, |stationaryResidual b a (x, y)| ≤
      (K + C) * (1 + ‖y‖ ^ 4) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
    intro x y
    have hS : 0 ≤ ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| := by positivity
    have h₄ := pow_nonneg (norm_nonneg y) 4
    calc |stationaryResidual b a (x, y)|
        ≤ |diffusionOperator b a x|
          + |transportOperator b (kineticCorrector b a (∇ a)) (x, y)| := abs_add_le _ _
      _ ≤ K * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)
          + C * (1 + ‖y‖ ^ 4) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
          add_le_add (hK a ha x) (hC a ha2 x y)
      _ ≤ (K + C) * (1 + ‖y‖ ^ 4) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 h₄) hS]
  calc ∫ p, stationaryResidual b a p ^ 2 ∂gaussianPhaseMeasure
      ≤ (K + C) ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) *
          ∫ x, (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 ∂torusVolume :=
        integral_sq_le_of_abs_le (continuous_norm_add_norm_add_abs ha2) hR
    _ ≤ (K + C) ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 8 ∂gaussianVelocityMeasure) *
          (3 * (∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume
            + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume + ∫ x, a x ^ 2 ∂torusVolume)) := by
        gcongr
        exact integral_sq_norm_add_norm_add_abs_le ha2
    _ = _ := by ring

end StationaryKFP
