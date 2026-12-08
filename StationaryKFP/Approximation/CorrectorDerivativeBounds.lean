/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Approximation.Commutator
import StationaryKFP.Approximation.CorrectorFormula
import StationaryKFP.Approximation.CorrectorPointwise
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# One more `x`-derivative of the corrector and of the diffusion operator

The parts of graph node `lem:stationary-residual-gradient-bound#by-H3` of
`main-ndim-projection.tex` (commit `1f1676f`) that do not involve the transport operator:

* the corrector bounds "with one additional `x`-derivative" (l.3413–3417): for the kinetic
  corrector `g[a] = −y·(∇ₓ a + c a) − ½ a (y⊗y − Id) : S` (`kineticCorrector`) and every `k`, the
  position derivative `∂ₓₖ g[a]` (`positionPartial`) satisfies
  `|∂ₓₖ g[a]| ≤ C (1 + |y|²)(|D²ₓ a| + |∇ₓ a| + |a|)`,
  `|∇_y ∂ₓₖ g[a]| ≤ C (1 + |y|)(|D²ₓ a| + |∇ₓ a| + |a|)` and
  `|∇ₓ ∂ₓₖ g[a]| ≤ C (1 + |y|²)(|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)`
  (`exists_positionPartial_kineticCorrector_pointwise_le`). These are the bounds
  `eq:g-stationary-pointwise`, `eq:gy-stationary-pointwise` and `eq:gx-stationary-pointwise`
  (l.3277–3302) with `∂ₓₖ g[a]` in place of `g[a]`, read off `eq:corrector-formula`
  (`kineticCorrector_eq_jacobian`) in the same way;
* `eq:grad-G-by-H3` (l.3396–3406): the diffusion operator `G a = ∇ₓ·(∇ₓ a + c a)`
  (`diffusionOperator`) satisfies `|∇ₓ(G a)| ≤ C (|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)` pointwise
  (`exists_norm_gradient_diffusionOperator_le`), hence `‖∇ₓ(G a)‖²_{L²} ≤ C ‖a‖²_{H³}`
  (`exists_integral_norm_gradient_diffusionOperator_sq_le`).

Each constant `C` depends only on `n` and on the smooth periodic drift `b`, and it is chosen
before the density `a` and the index `k`. In the norms used here, `|D^k a(x)|`
is the operator norm of `iteratedFDeriv ℝ k a x`, and
`‖a‖²_{H³} = ‖D³ₓ a‖²_{L²} + ‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²}`.

The source states these bounds for the solution `u = u_ε` and uses only the formulas of `g[u]`
and of `G u`. They are proved here for every `C³` density (the pointwise bounds) and for every
smooth periodic density (the `L²` bound), so for the solution they need only its smoothness and
periodicity, which are part of the frozen solution class `IsCorrectedStationaryDensity` (`Defs`).
Nothing here uses the equation, positivity, the Krein–Rutman theorem, the strong maximum
principle, elliptic regularity, or the existence or uniqueness of the solution, and nothing
assumes `n ≥ 2` or `∇ₓ·b = 0`.

The first bound is `|∂ₓₖ g[a]| ≤ |∇ₓ g[a]|` with
`exists_kineticCorrector_pointwise_le`. For the other two, the proof differentiates the formula
of the corrector in `x`. As in `Approximation/CorrectorPointwise`,
`g[a](x, y) = −(Dₓ a) y − a q` with `q = ⟪y, c⟫ + ½ (⟪y, (D_x b) y⟫ − ∇ₓ·b)`, so
`∂ₓₖ g[a] = −(D²ₓ a)(eₖ, y) − (∂ₖ a) q − a ∂ₖ q`, where
`∂ₖ q = ⟪y, ∂ₖ c⟫ + ½ (⟪y, (∂ₖ D_x b) y⟫ − ∂ₖ ∇ₓ·b)` has the same form. The derivatives in `y`
and in `x` of these polynomials in `y` are bounded at `x` by `a` and its first three derivatives
at `x`, by the derivatives of `b` of orders one to three, and by `c`, `∇ₓ·b` and their first two
derivatives; these coefficients are bounded uniformly because `b` is smooth and `ℤⁿ`-periodic
(`IsPeriodic.exists_norm_iteratedFDeriv_le`). Derivatives of order three are bounded through
`iteratedFDeriv`. For `G a`, the flux `F = ∇ₓ a + a c` gives `|∇ₓ(∇ₓ·F)| ≤ n |D²ₓ F|`, and the
Leibniz rule gives `|D²ₓ F| ≤ |D³ₓ a| + |a| |D²c| + 2 |∇ₓ a| |Dc| + |D²ₓ a| |c|`. The `L²` bound
squares the pointwise bound and integrates it over `𝕋ⁿ`; continuous functions are square
integrable on the unit cube (`memLp_torus_of_continuous`).
-/

public section

open MeasureTheory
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

/-! ### Calculus helpers -/

/-- The derivative of `x ↦ L(x) v` for a differentiable family `L` of continuous linear maps. -/
private theorem hasFDerivAt_clm_apply_const {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Vec n → F →L[ℝ] G}
    {L' : Vec n →L[ℝ] F →L[ℝ] G} {x : Vec n} (h : HasFDerivAt L L' x) (v : F) :
    HasFDerivAt (fun x' => L x' v) (L'.flip v) x := by
  simpa using h.clm_apply (hasFDerivAt_const v x)

/-- `‖L.flip v‖ ≤ ‖L‖ ‖v‖`. -/
private theorem norm_flip_apply_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : Vec n →L[ℝ] F →L[ℝ] G) (v : F) :
    ‖L.flip v‖ ≤ ‖L‖ * ‖v‖ :=
  (L.flip.le_opNorm v).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])

/-- The coordinate unit vectors have norm one. -/
private theorem norm_single_one (k : Fin n) : ‖(EuclideanSpace.single k 1 : Vec n)‖ = 1 := by
  simp

/-- A continuous linear map at a coordinate unit vector: `‖L eₖ‖ ≤ ‖L‖`. -/
private theorem norm_apply_single_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec n →L[ℝ] F) (k : Fin n) : ‖L (EuclideanSpace.single k 1)‖ ≤ ‖L‖ :=
  (L.le_opNorm _).trans_eq (by rw [norm_single_one, mul_one])

/-- A partial derivative is bounded by the gradient: `|∂ₖ f(x)| ≤ |∇ f(x)|`. -/
private theorem abs_fderiv_single_le (f : Vec n → ℝ) (x : Vec n) (k : Fin n) :
    |fderiv ℝ f x (EuclideanSpace.single k 1)| ≤ ‖∇ f x‖ := by
  rw [norm_gradient_eq, ← Real.norm_eq_abs]
  exact norm_apply_single_le _ k

/-- Evaluation at `w` has norm at most `|w|`. -/
private theorem norm_clm_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Vec n) : ‖ContinuousLinearMap.apply ℝ F w‖ ≤ ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun L => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact L.le_opNorm w

/-- `|D²f(x)|` is the norm of the second derivative `fderiv ℝ (fderiv ℝ f) x`. -/
private theorem norm_iteratedFDeriv_two_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec n → F) (x : Vec n) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
  rw [norm_iteratedFDeriv_one] at h
  exact h.symm

/-- `‖D²f(x) v‖ ≤ |D²f(x)| |v|`. -/
private theorem norm_fderiv_fderiv_apply_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Vec n → F) (x v : Vec n) :
    ‖fderiv ℝ (fderiv ℝ f) x v‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ := by
  rw [norm_iteratedFDeriv_two_eq]
  exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm v

/-- The derivative of `x ↦ (D f)(x) v`, of norm at most `|D²f(x)| |v|`. -/
private theorem exists_hasFDerivAt_fderiv_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec n → F} (hf : ContDiff ℝ 2 f) (x v : Vec n) :
    ∃ T : Vec n →L[ℝ] F, HasFDerivAt (fun x' => fderiv ℝ f x' v) T x ∧
      ‖T‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  refine ⟨(fderiv ℝ (fderiv ℝ f) x).flip v, hasFDerivAt_clm_apply_const hDf.hasFDerivAt v, ?_⟩
  rw [norm_iteratedFDeriv_two_eq]
  exact norm_flip_apply_le _ v

/-- The derivative of `x ↦ (D²f)(x)(v, w)`, of norm at most `|D³f(x)| |v| |w|`. -/
private theorem exists_hasFDerivAt_fderiv_fderiv_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec n → F} (hf : ContDiff ℝ 3 f) (x v w : Vec n) :
    ∃ T : Vec n →L[ℝ] F, HasFDerivAt (fun x' => fderiv ℝ (fderiv ℝ f) x' v w) T x ∧
      ‖T‖ ≤ ‖iteratedFDeriv ℝ 3 f x‖ * (‖v‖ * ‖w‖) := by
  have hDf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hh : ContDiff ℝ 2 (fun z => fderiv ℝ f z w) := hDf.clm_apply contDiff_const
  have heq : (fun x' => fderiv ℝ (fderiv ℝ f) x' v w) =
      fun x' => fderiv ℝ (fun z => fderiv ℝ f z w) x' v := by
    funext x'
    rw [(hasFDerivAt_clm_apply_const ((hDf.differentiable (by norm_num) x').hasFDerivAt)
      w).fderiv]
    rfl
  obtain ⟨T, hT, hT_le⟩ := exists_hasFDerivAt_fderiv_apply hh x v
  refine ⟨T, by rw [heq]; exact hT, hT_le.trans ?_⟩
  have h₁ : ‖iteratedFDeriv ℝ 2 (fun z => fderiv ℝ f z w) x‖ ≤
      ‖ContinuousLinearMap.apply ℝ F w‖ * ‖iteratedFDeriv ℝ 2 (fderiv ℝ f) x‖ :=
    (ContinuousLinearMap.apply ℝ F w).norm_iteratedFDeriv_comp_left hDf.contDiffAt
      (by norm_num)
  have h₂ : ‖iteratedFDeriv ℝ 2 (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ :=
    norm_iteratedFDeriv_fderiv
  have h₃ := norm_clm_apply_le (F := F) w
  calc ‖iteratedFDeriv ℝ 2 (fun z => fderiv ℝ f z w) x‖ * ‖v‖
      ≤ (‖w‖ * ‖iteratedFDeriv ℝ 3 f x‖) * ‖v‖ := by
        gcongr
        rw [← h₂]
        exact h₁.trans (by gcongr)
    _ = ‖iteratedFDeriv ℝ 3 f x‖ * (‖v‖ * ‖w‖) := by ring

/-- A smooth periodic function has bounded derivatives up to order `m`, with one constant. -/
private theorem exists_norm_iteratedFDeriv_le_of_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec n → F} (hf : ContDiff ℝ ∞ f) (hper : IsPeriodic f) (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K := by
  induction m with
  | zero =>
    obtain ⟨K, hK, h⟩ := hper.exists_norm_iteratedFDeriv_le hf 0
    exact ⟨K, hK, fun i hi x => by rw [Nat.le_zero.1 hi]; exact h x⟩
  | succ m ih =>
    obtain ⟨K, hK, h⟩ := ih
    obtain ⟨K', -, h'⟩ := hper.exists_norm_iteratedFDeriv_le hf (m + 1)
    refine ⟨max K K', le_max_of_le_left hK, fun i hi x => ?_⟩
    rcases Nat.lt_or_ge i (m + 1) with h₁ | h₁
    · exact (h i (Nat.lt_succ_iff.1 h₁) x).trans (le_max_left _ _)
    · rw [le_antisymm hi h₁]
      exact (h' x).trans (le_max_right _ _)

/-! ### The quadratic polynomial `⟪y, γ⟫ + ½ (⟪y, β⟫ − d)` -/

/-- `|⟪y, γ⟫ + ½ (⟪y, β⟫ − d)| ≤ (1 + |y|²)(Γ + B + D)` when `|γ| ≤ Γ`, `|β| ≤ B |y|` and
`|d| ≤ D`. -/
private theorem abs_quadratic_le {γ β y : Vec n} {d Γ B D : ℝ} (hγ : ‖γ‖ ≤ Γ)
    (hβ : ‖β‖ ≤ B * ‖y‖) (hB : 0 ≤ B) (hd : |d| ≤ D) :
    |⟪y, γ⟫ + 1 / 2 * (⟪y, β⟫ - d)| ≤ (1 + ‖y‖ ^ 2) * (Γ + B + D) := by
  have hy := norm_nonneg y
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hγ
  have hD : 0 ≤ D := (abs_nonneg _).trans hd
  have h₁ : |⟪y, γ⟫| ≤ ‖y‖ * Γ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hγ hy)
  have h₂ : |⟪y, β⟫| ≤ B * ‖y‖ ^ 2 := by
    calc |⟪y, β⟫| ≤ ‖y‖ * ‖β‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * (B * ‖y‖) := mul_le_mul_of_nonneg_left hβ hy
      _ = B * ‖y‖ ^ 2 := by ring
  have hT₁ : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₂ : ‖y‖ ^ 2 / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₃ : (1 : ℝ) / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  calc |⟪y, γ⟫ + 1 / 2 * (⟪y, β⟫ - d)|
      ≤ |⟪y, γ⟫| + 1 / 2 * (|⟪y, β⟫| + |d|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
        exact abs_sub _ _
    _ ≤ ‖y‖ * Γ + 1 / 2 * (B * ‖y‖ ^ 2 + D) := by gcongr
    _ = Γ * ‖y‖ + B * (‖y‖ ^ 2 / 2) + D * (1 / 2) := by ring
    _ ≤ Γ * (1 + ‖y‖ ^ 2) + B * (1 + ‖y‖ ^ 2) + D * (1 + ‖y‖ ^ 2) := by gcongr
    _ = (1 + ‖y‖ ^ 2) * (Γ + B + D) := by ring

/-- The derivative in `y` of `⟪y, γ⟫ + ½ (⟪y, B y⟫ − d)`. -/
private theorem hasFDerivAt_quadratic_snd (γ : Vec n) (B : Vec n →L[ℝ] Vec n) (d : ℝ)
    (y : Vec n) :
    HasFDerivAt (fun y' : Vec n => ⟪y', γ⟫ + 1 / 2 * (⟪y', B y'⟫ - d))
      (innerSL ℝ γ + (1 / 2 : ℝ) • ((innerSL ℝ y).comp B + innerSL ℝ (B y))) y := by
  have h₁ : HasFDerivAt (fun y' : Vec n => ⟪y', γ⟫) (innerSL ℝ γ) y := by
    have e : (fun y' : Vec n => ⟪y', γ⟫) = ⇑(innerSL ℝ γ) :=
      funext fun y' => by rw [innerSL_apply_apply, real_inner_comm]
    rw [e]
    exact (innerSL ℝ γ).hasFDerivAt
  have h₂ : HasFDerivAt (fun y' : Vec n => ⟪y', B y'⟫)
      ((innerSL ℝ y).comp B + innerSL ℝ (B y)) y :=
    ((hasFDerivAt_id y).inner ℝ B.hasFDerivAt).congr_fderiv (by
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm])
  exact h₁.fun_add ((h₂.sub_const d).const_mul (1 / 2))

/-- The `y`-derivative of `⟪y, γ⟫ + ½ (⟪y, B y⟫ − d)` has norm at most `|γ| + |B| |y|`. -/
private theorem norm_quadratic_snd_le (γ : Vec n) (B : Vec n →L[ℝ] Vec n) (y : Vec n) :
    ‖innerSL ℝ γ + (1 / 2 : ℝ) • ((innerSL ℝ y).comp B + innerSL ℝ (B y))‖ ≤
      ‖γ‖ + ‖B‖ * ‖y‖ := by
  calc _ ≤ ‖innerSL ℝ γ‖ + ‖(1 / 2 : ℝ) • ((innerSL ℝ y).comp B + innerSL ℝ (B y))‖ :=
        norm_add_le _ _
    _ ≤ ‖γ‖ + 1 / 2 * (‖innerSL ℝ y‖ * ‖B‖ + ‖innerSL ℝ (B y)‖) := by
        rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _)
    _ ≤ ‖γ‖ + 1 / 2 * (‖y‖ * ‖B‖ + ‖B‖ * ‖y‖) := by
        rw [innerSL_apply_norm, innerSL_apply_norm]
        gcongr
        exact B.le_opNorm y
    _ = ‖γ‖ + ‖B‖ * ‖y‖ := by ring

/-- The derivative in `x` of `⟪y, γ(x)⟫ + ½ (⟪y, β(x)⟫ − δ(x))`. -/
private theorem hasFDerivAt_quadratic_fst {γ β : Vec n → Vec n} {δ : Vec n → ℝ}
    {γ' β' : Vec n →L[ℝ] Vec n} {δ' : Vec n →L[ℝ] ℝ} {x : Vec n} (hγ : HasFDerivAt γ γ' x)
    (hβ : HasFDerivAt β β' x) (hδ : HasFDerivAt δ δ' x) (y : Vec n) :
    HasFDerivAt (fun x' => ⟪y, γ x'⟫ + 1 / 2 * (⟪y, β x'⟫ - δ x'))
      ((innerSL ℝ y).comp γ' + (1 / 2 : ℝ) • ((innerSL ℝ y).comp β' - δ')) x :=
  ((innerSL ℝ y).hasFDerivAt.comp x hγ).fun_add
    ((((innerSL ℝ y).hasFDerivAt.comp x hβ).fun_sub hδ).const_mul (1 / 2))

/-- The `x`-derivative of `⟪y, γ⟫ + ½ (⟪y, β⟫ − δ)` has norm at most `(1 + |y|²)(Γ + B + D)` when
`|Dγ| ≤ Γ`, `|Dβ| ≤ B |y|` and `|Dδ| ≤ D`. -/
private theorem norm_quadratic_fst_le {γ' β' : Vec n →L[ℝ] Vec n} {δ' : Vec n →L[ℝ] ℝ}
    {y : Vec n} {Γ B D : ℝ} (hγ : ‖γ'‖ ≤ Γ) (hβ : ‖β'‖ ≤ B * ‖y‖) (hB : 0 ≤ B)
    (hδ : ‖δ'‖ ≤ D) :
    ‖(innerSL ℝ y).comp γ' + (1 / 2 : ℝ) • ((innerSL ℝ y).comp β' - δ')‖ ≤
      (1 + ‖y‖ ^ 2) * (Γ + B + D) := by
  have hy := norm_nonneg y
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hγ
  have hD : 0 ≤ D := (norm_nonneg _).trans hδ
  have hT₁ : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₂ : ‖y‖ ^ 2 / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  have hT₃ : (1 : ℝ) / 2 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
  calc _ ≤ ‖(innerSL ℝ y).comp γ'‖ + ‖(1 / 2 : ℝ) • ((innerSL ℝ y).comp β' - δ')‖ :=
        norm_add_le _ _
    _ ≤ ‖y‖ * Γ + 1 / 2 * (‖y‖ * (B * ‖y‖) + D) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by rw [innerSL_apply_norm]; gcongr)
        · refine (norm_sub_le _ _).trans (add_le_add ?_ hδ)
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [innerSL_apply_norm]
          gcongr
    _ = Γ * ‖y‖ + B * (‖y‖ ^ 2 / 2) + D * (1 / 2) := by ring
    _ ≤ Γ * (1 + ‖y‖ ^ 2) + B * (1 + ‖y‖ ^ 2) + D * (1 + ‖y‖ ^ 2) := by gcongr
    _ = (1 + ‖y‖ ^ 2) * (Γ + B + D) := by ring

/-! ### The position derivative of the corrector -/

/-- **The formula for `∂ₓₖ g[a]`**: with `e = eₖ` and `q = ⟪y, c⟫ + ½ (⟪y, (D_x b) y⟫ − ∇ₓ·b)`,
`∂ₓₖ g[a](x, y) = −(D²ₓ a)(e, y) − (∂ₖ a) q − a ∂ₖ q`, where
`∂ₖ q = ⟪y, ∂ₖ c⟫ + ½ (⟪y, (∂ₖ D_x b) y⟫ − ∂ₖ ∇ₓ·b)`. -/
private theorem positionPartial_kineticCorrector_eq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ 2 a) (k : Fin n) (x y : Vec n) :
    positionPartial k (kineticCorrector b a (∇ a)) (x, y) =
      -fderiv ℝ (fderiv ℝ a) x (EuclideanSpace.single k 1) y
        - (fderiv ℝ a x (EuclideanSpace.single k 1) * (⟪y, acceleration b x⟫
            + 1 / 2 * (⟪y, fderiv ℝ b x y⟫ - divergence b x))
          + a x * (⟪y, fderiv ℝ (acceleration b) x (EuclideanSpace.single k 1)⟫
            + 1 / 2 * (⟪y, fderiv ℝ (fderiv ℝ b) x (EuclideanSpace.single k 1) y⟫
              - fderiv ℝ (divergence b) x (EuclideanSpace.single k 1)))) := by
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have hc : HasFDerivAt (acceleration b) (fderiv ℝ (acceleration b) x) x :=
    ((contDiff_acceleration hb).differentiable (by simp) x).hasFDerivAt
  have hB : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) x) x :=
    (hDb.differentiable (by simp) x).hasFDerivAt
  have hdv : HasFDerivAt (divergence b) (fderiv ℝ (divergence b) x) x :=
    ((contDiff_divergence hb).differentiable (by simp) x).hasFDerivAt
  have hDa : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) x) x :=
    ((ha.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x).hasFDerivAt
  have haD : HasFDerivAt a (fderiv ℝ a x) x := (ha.differentiable (by simp) x).hasFDerivAt
  have hd := (hasFDerivAt_clm_apply_const hDa y).fun_neg.fun_sub
    (haD.fun_mul (hasFDerivAt_quadratic_fst hc (hasFDerivAt_clm_apply_const hB y) hdv y))
  have hf : (fun x' => kineticCorrector b a (∇ a) (x', y)) = fun x' =>
      -fderiv ℝ a x' y - a x' * (⟪y, acceleration b x'⟫
        + 1 / 2 * (⟪y, fderiv ℝ b x' y⟫ - divergence b x')) :=
    funext fun x' => kineticCorrector_eq b a x' y
  show fderiv ℝ (fun x' => kineticCorrector b a (∇ a) (x', y)) x (EuclideanSpace.single k 1) = _
  rw [hf, hd.fderiv]
  simp only [sub_apply, neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-! ### Norms of the derivatives and arithmetic -/

/-- `‖−T − (s P + t Q)‖ ≤ ‖T‖ + |s| ‖P‖ + |t| ‖Q‖`. -/
private theorem norm_neg_sub_smul_add_le (T P Q : Vec n →L[ℝ] ℝ) (s t : ℝ) :
    ‖-T - (s • P + t • Q)‖ ≤ ‖T‖ + (|s| * ‖P‖ + |t| * ‖Q‖) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add le_rfl ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- `‖−T − ((s P + p S) + (t Q + q D))‖ ≤ ‖T‖ + |s| ‖P‖ + |p| ‖S‖ + |t| ‖Q‖ + |q| ‖D‖`. -/
private theorem norm_neg_sub_smul_add_smul_le (T P S Q D : Vec n →L[ℝ] ℝ) (s p t q : ℝ) :
    ‖-T - ((s • P + p • S) + (t • Q + q • D))‖ ≤
      ‖T‖ + ((|s| * ‖P‖ + |p| * ‖S‖) + (|t| * ‖Q‖ + |q| * ‖D‖)) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The arithmetic of the bound for `∇_y ∂ₓₖ g[a]`. -/
private theorem arith_snd {A₂ A₁ A₀ K t : ℝ} (hA₂ : 0 ≤ A₂) (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀)
    (hK : 0 ≤ K) (ht : 0 ≤ t) :
    A₂ + (A₁ * (K + K * t) + A₀ * (K + K * t)) ≤ (1 + K) * (1 + t) * (A₂ + A₁ + A₀) := by
  nlinarith [mul_nonneg hA₂ ht, mul_nonneg hA₂ hK, mul_nonneg (mul_nonneg hA₂ hK) ht,
    mul_nonneg hA₁ ht, mul_nonneg hA₀ ht]

/-- The arithmetic of the bound for `∇ₓ ∂ₓₖ g[a]`. -/
private theorem arith_fst {A₃ A₂ A₁ A₀ M s t : ℝ} (hA₃ : 0 ≤ A₃) (hA₂ : 0 ≤ A₂) (hA₁ : 0 ≤ A₁)
    (hA₀ : 0 ≤ A₀) (hM : 0 ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) :
    A₃ * s + ((A₁ * (t * M) + t * M * A₂) + (A₀ * (t * M) + t * M * A₁)) ≤
      (1 + 2 * M) * t * (A₃ + A₂ + A₁ + A₀) := by
  have ht : 0 ≤ t := hs.trans hst
  nlinarith [mul_nonneg hA₃ (sub_nonneg.2 hst), mul_nonneg (mul_nonneg hM ht) hA₃,
    mul_nonneg ht hA₂, mul_nonneg (mul_nonneg hM ht) hA₂, mul_nonneg ht hA₁, mul_nonneg ht hA₀,
    mul_nonneg (mul_nonneg hM ht) hA₀]

/-! ### The corrector with one more `x`-derivative -/

/-- **The corrector bounds with one additional `x`-derivative** (proof of
`lem:stationary-residual-gradient-bound`, graph node
`lem:stationary-residual-gradient-bound#by-H3`, l.3413–3417, read off `eq:corrector-formula` as
at l.3277–3302): there is `C`, depending only on `n` and `b`, such that for every `C³` density
`a`, every `k` and all `x`, `y`, the derivative `∂ₓₖ g[a]` satisfies
`|∂ₓₖ g[a]| ≤ C (1 + |y|²)(|D²ₓ a| + |∇ₓ a| + |a|)`,
`|∇_y ∂ₓₖ g[a]| ≤ C (1 + |y|)(|D²ₓ a| + |∇ₓ a| + |a|)` and
`|∇ₓ ∂ₓₖ g[a]| ≤ C (1 + |y|²)(|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)`, with `a` and its derivatives
taken at `x`. -/
theorem exists_positionPartial_kineticCorrector_pointwise_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ 3 a → ∀ (k : Fin n) (x y : Vec n),
      |positionPartial k (kineticCorrector b a (∇ a)) (x, y)| ≤
          C * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ∧
        ‖∇ (fun y' => positionPartial k (kineticCorrector b a (∇ a)) (x, y')) y‖ ≤
          C * (1 + ‖y‖) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ∧
        ‖∇ (fun x' => positionPartial k (kineticCorrector b a (∇ a)) (x', y)) x‖ ≤
          C * (1 + ‖y‖ ^ 2) *
            (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  obtain ⟨C₀, hC₀, hg⟩ := exists_kineticCorrector_pointwise_le hb hb_per
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hdv : ContDiff ℝ ∞ (divergence b) := contDiff_divergence hb
  obtain ⟨Kc, hKc, hKc'⟩ :=
    exists_norm_iteratedFDeriv_le_of_le hc hb_per.isPeriodic_acceleration 2
  obtain ⟨Kb, hKb, hKb'⟩ := exists_norm_iteratedFDeriv_le_of_le hb hb_per 3
  obtain ⟨Kd, hKd, hKd'⟩ :=
    exists_norm_iteratedFDeriv_le_of_le hdv (isPeriodic_divergence hb_per) 2
  set K := Kc + Kb + Kd with hK_def
  have hK : 0 ≤ K := by positivity
  -- the coefficients `c`, `b`, `∇ₓ·b` and their derivatives are bounded by `K`
  have c0 : ∀ x, ‖acceleration b x‖ ≤ K := fun x => by
    have h := hKc' 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero] at h
    linarith
  have c1 : ∀ x, ‖fderiv ℝ (acceleration b) x‖ ≤ K := fun x => by
    have h := hKc' 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one] at h
    linarith
  have c2 : ∀ x, ‖iteratedFDeriv ℝ 2 (acceleration b) x‖ ≤ K := fun x => by
    have h := hKc' 2 le_rfl x
    linarith
  have b1 : ∀ x, ‖fderiv ℝ b x‖ ≤ K := fun x => by
    have h := hKb' 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one] at h
    linarith
  have b2 : ∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ K := fun x => by
    have h := hKb' 2 (by norm_num) x
    linarith
  have b3 : ∀ x, ‖iteratedFDeriv ℝ 3 b x‖ ≤ K := fun x => by
    have h := hKb' 3 le_rfl x
    linarith
  have d0 : ∀ x, |divergence b x| ≤ K := fun x => by
    have h := hKd' 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    linarith
  have d1 : ∀ x, ‖fderiv ℝ (divergence b) x‖ ≤ K := fun x => by
    have h := hKd' 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one] at h
    linarith
  have d2 : ∀ x, ‖iteratedFDeriv ℝ 2 (divergence b) x‖ ≤ K := fun x => by
    have h := hKd' 2 le_rfl x
    linarith
  refine ⟨C₀ + 1 + 6 * K, by positivity, fun a ha k x y => ⟨?_, ?_, ?_⟩⟩
  · -- `|∂ₓₖ g[a]| ≤ |∇ₓ g[a]|`, and `exists_kineticCorrector_pointwise_le`
    have hpt := (hg a (ha.of_le (by norm_num)) x y).2.2
    have hle : |positionPartial k (kineticCorrector b a (∇ a)) (x, y)| ≤
        ‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖ :=
      abs_fderiv_single_le (fun x' => kineticCorrector b a (∇ a) (x', y)) x k
    have hs : 0 ≤ (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by positivity
    calc _ ≤ _ := hle
      _ ≤ C₀ * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := hpt
      _ ≤ (C₀ + 1 + 6 * K) * (1 + ‖y‖ ^ 2) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hs
  · -- the derivative in `y` of the formula for `∂ₓₖ g[a]`
    have ha2 : ContDiff ℝ 2 a := ha.of_le (by norm_num)
    set e : Vec n := EuclideanSpace.single k 1 with he
    have hf : (fun y' => positionPartial k (kineticCorrector b a (∇ a)) (x, y')) = fun y' =>
        -fderiv ℝ (fderiv ℝ a) x e y'
          - (fderiv ℝ a x e * (⟪y', acceleration b x⟫
              + 1 / 2 * (⟪y', fderiv ℝ b x y'⟫ - divergence b x))
            + a x * (⟪y', fderiv ℝ (acceleration b) x e⟫
              + 1 / 2 * (⟪y', fderiv ℝ (fderiv ℝ b) x e y'⟫ - fderiv ℝ (divergence b) x e))) :=
      funext fun y' => positionPartial_kineticCorrector_eq hb ha2 k x y'
    have hd := (fderiv ℝ (fderiv ℝ a) x e).hasFDerivAt.fun_neg.fun_sub
      (((hasFDerivAt_quadratic_snd (acceleration b x) (fderiv ℝ b x) (divergence b x)
          y).const_mul (fderiv ℝ a x e)).fun_add
        ((hasFDerivAt_quadratic_snd (fderiv ℝ (acceleration b) x e)
          (fderiv ℝ (fderiv ℝ b) x e) (fderiv ℝ (divergence b) x e) y).const_mul (a x)))
    rw [hf, norm_gradient_eq, hd.fderiv]
    have hΛ : ‖fderiv ℝ (fderiv ℝ a) x e‖ ≤ ‖iteratedFDeriv ℝ 2 a x‖ :=
      (norm_fderiv_fderiv_apply_le a x e).trans_eq (by rw [he, norm_single_one, mul_one])
    have hs : |fderiv ℝ a x e| ≤ ‖∇ a x‖ := abs_fderiv_single_le a x k
    have hB₁ : ‖fderiv ℝ (fderiv ℝ b) x e‖ ≤ K :=
      (norm_fderiv_fderiv_apply_le b x e).trans
        (by rw [he, norm_single_one, mul_one]; exact b2 x)
    have hQ₁ := (norm_quadratic_snd_le (acceleration b x) (fderiv ℝ b x) y).trans
      (add_le_add (c0 x) (mul_le_mul_of_nonneg_right (b1 x) (norm_nonneg y)))
    have hQ₂ := (norm_quadratic_snd_le (fderiv ℝ (acceleration b) x e)
      (fderiv ℝ (fderiv ℝ b) x e) y).trans
      (add_le_add ((norm_apply_single_le _ k).trans (c1 x))
        (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg y)))
    calc _ ≤ _ := norm_neg_sub_smul_add_le _ _ _ _ _
      _ ≤ ‖iteratedFDeriv ℝ 2 a x‖ + (‖∇ a x‖ * (K + K * ‖y‖) + |a x| * (K + K * ‖y‖)) := by
        gcongr
      _ ≤ (1 + K) * (1 + ‖y‖) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
        arith_snd (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) hK (norm_nonneg _)
      _ ≤ (C₀ + 1 + 6 * K) * (1 + ‖y‖) * (‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        gcongr ?_ * _ * _
        linarith
  · -- the derivative in `x` of the formula for `∂ₓₖ g[a]`
    have ha2 : ContDiff ℝ 2 a := ha.of_le (by norm_num)
    set e : Vec n := EuclideanSpace.single k 1 with he
    have hf : (fun x' => positionPartial k (kineticCorrector b a (∇ a)) (x', y)) = fun x' =>
        -fderiv ℝ (fderiv ℝ a) x' e y
          - (fderiv ℝ a x' e * (⟪y, acceleration b x'⟫
              + 1 / 2 * (⟪y, fderiv ℝ b x' y⟫ - divergence b x'))
            + a x' * (⟪y, fderiv ℝ (acceleration b) x' e⟫
              + 1 / 2 * (⟪y, fderiv ℝ (fderiv ℝ b) x' e y⟫ - fderiv ℝ (divergence b) x' e))) :=
      funext fun x' => positionPartial_kineticCorrector_eq hb ha2 k x' y
    obtain ⟨T₁, hT₁, hT₁_le⟩ := exists_hasFDerivAt_fderiv_fderiv_apply ha x e y
    obtain ⟨S, hS, hS_le⟩ := exists_hasFDerivAt_fderiv_apply ha2 x e
    obtain ⟨Bβ, hBβ, hBβ_le⟩ := exists_hasFDerivAt_fderiv_apply (hb.of_le (by simp)) x y
    obtain ⟨Cγ, hCγ, hCγ_le⟩ := exists_hasFDerivAt_fderiv_apply (hc.of_le (by simp)) x e
    obtain ⟨B₃, hB₃, hB₃_le⟩ :=
      exists_hasFDerivAt_fderiv_fderiv_apply (hb.of_le (by simp)) x e y
    obtain ⟨Dδ, hDδ, hDδ_le⟩ := exists_hasFDerivAt_fderiv_apply (hdv.of_le (by simp)) x e
    have hc' : HasFDerivAt (acceleration b) (fderiv ℝ (acceleration b) x) x :=
      (hc.differentiable (by simp) x).hasFDerivAt
    have hdv' : HasFDerivAt (divergence b) (fderiv ℝ (divergence b) x) x :=
      (hdv.differentiable (by simp) x).hasFDerivAt
    have haD : HasFDerivAt a (fderiv ℝ a x) x := (ha.differentiable (by norm_num) x).hasFDerivAt
    have hd := hT₁.fun_neg.fun_sub
      ((hS.fun_mul (hasFDerivAt_quadratic_fst hc' hBβ hdv' y)).fun_add
        (haD.fun_mul (hasFDerivAt_quadratic_fst hCγ hB₃ hDδ y)))
    rw [hf, norm_gradient_eq, hd.fderiv]
    have hy := norm_nonneg y
    have he1 : ‖e‖ = 1 := norm_single_one k
    -- the bounds of the pieces
    have hT : ‖T₁‖ ≤ ‖iteratedFDeriv ℝ 3 a x‖ * ‖y‖ := hT₁_le.trans_eq (by rw [he1, one_mul])
    have hs : |fderiv ℝ a x e| ≤ ‖∇ a x‖ := abs_fderiv_single_le a x k
    have hS' : ‖S‖ ≤ ‖iteratedFDeriv ℝ 2 a x‖ := hS_le.trans_eq (by rw [he1, mul_one])
    have hDa : ‖fderiv ℝ a x‖ ≤ ‖∇ a x‖ := (norm_gradient_eq a x).ge
    have hBβ' : ‖Bβ‖ ≤ K * ‖y‖ := hBβ_le.trans (mul_le_mul_of_nonneg_right (b2 x) hy)
    have hβ₁ : ‖fderiv ℝ b x y‖ ≤ K * ‖y‖ :=
      ((fderiv ℝ b x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (b1 x) hy)
    have hCγ' : ‖Cγ‖ ≤ K := hCγ_le.trans (by rw [he1, mul_one]; exact c2 x)
    have hB₃' : ‖B₃‖ ≤ K * ‖y‖ :=
      hB₃_le.trans (by rw [he1, one_mul]; exact mul_le_mul_of_nonneg_right (b3 x) hy)
    have hDδ' : ‖Dδ‖ ≤ K := hDδ_le.trans (by rw [he1, mul_one]; exact d2 x)
    have hγ₂ : ‖fderiv ℝ (acceleration b) x e‖ ≤ K := (norm_apply_single_le _ k).trans (c1 x)
    have hB₂ : ‖fderiv ℝ (fderiv ℝ b) x e‖ ≤ K :=
      (norm_fderiv_fderiv_apply_le b x e).trans (by rw [he1, mul_one]; exact b2 x)
    have hβ₂ : ‖fderiv ℝ (fderiv ℝ b) x e y‖ ≤ K * ‖y‖ :=
      ((fderiv ℝ (fderiv ℝ b) x e).le_opNorm y).trans (mul_le_mul_of_nonneg_right hB₂ hy)
    have hδ₂ : |fderiv ℝ (divergence b) x e| ≤ K :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_apply_single_le _ k).trans (d1 x))
    have hQ₁' := norm_quadratic_fst_le (c1 x) hBβ' hK (d1 x)
    have hQ₁ := abs_quadratic_le (c0 x) hβ₁ hK (d0 x)
    have hQ₂' := norm_quadratic_fst_le hCγ' hB₃' hK hDδ'
    have hQ₂ := abs_quadratic_le hγ₂ hβ₂ hK hδ₂
    calc _ ≤ _ := norm_neg_sub_smul_add_smul_le _ _ _ _ _ _ _ _ _
      _ ≤ ‖iteratedFDeriv ℝ 3 a x‖ * ‖y‖
          + ((‖∇ a x‖ * ((1 + ‖y‖ ^ 2) * (K + K + K))
            + (1 + ‖y‖ ^ 2) * (K + K + K) * ‖iteratedFDeriv ℝ 2 a x‖)
          + (|a x| * ((1 + ‖y‖ ^ 2) * (K + K + K))
            + (1 + ‖y‖ ^ 2) * (K + K + K) * ‖∇ a x‖)) := by
        gcongr
      _ ≤ (1 + 2 * (K + K + K)) * (1 + ‖y‖ ^ 2) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
        arith_fst (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (abs_nonneg _)
          (by positivity) hy (by nlinarith)
      _ ≤ (C₀ + 1 + 6 * K) * (1 + ‖y‖ ^ 2) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        gcongr ?_ * _ * _
        linarith

/-! ### The gradient of the diffusion operator -/

/-- A coordinate of a continuous linear map: `‖πᵢ ∘ L‖ ≤ ‖L‖`. -/
private theorem norm_proj_comp_le (i : Fin n) (L : Vec n →L[ℝ] Vec n) :
    ‖(EuclideanSpace.proj i).comp L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v =>
    (PiLp.norm_apply_le (L v) i).trans (L.le_opNorm v)

/-- The arithmetic of the bound for `∇ₓ(G a)`. -/
private theorem arith_diffusion {A₃ A₂ A₁ A₀ K : ℝ} (hA₃ : 0 ≤ A₃) (hA₂ : 0 ≤ A₂)
    (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀) (hK : 0 ≤ K) :
    A₃ + (A₀ * K + 2 * A₁ * K + A₂ * K) ≤ (1 + 4 * K) * (A₃ + A₂ + A₁ + A₀) := by
  nlinarith [mul_nonneg hK hA₃, mul_nonneg hK hA₂, mul_nonneg hK hA₁, mul_nonneg hK hA₀]

/-- **The gradient of `G u`, pointwise** (proof of `lem:stationary-residual-gradient-bound`,
graph node `lem:stationary-residual-gradient-bound#by-H3`, `eq:grad-G-by-H3`, l.3396–3406):
since `G a = Δₓ a + c·∇ₓ a + (∇ₓ·c) a` with `c`, `∇ₓ c` and `∇ₓ(∇ₓ·c)` bounded, there is `C`,
depending only on `n` and `b`, such that for every `C³` density `a` and every `x`,
`|∇ₓ(G a)(x)| ≤ C (|D³ₓ a(x)| + |D²ₓ a(x)| + |∇ₓ a(x)| + |a(x)|)`. The proof writes
`G a = ∇ₓ·F` with the flux `F = ∇ₓ a + a c`, so `|∇ₓ(G a)| ≤ n |D²ₓ F|`, and bounds `|D²ₓ F|` by the
Leibniz rule. -/
theorem exists_norm_gradient_diffusionOperator_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ 3 a → ∀ x : Vec n,
      ‖∇ (diffusionOperator b a) x‖ ≤
        C * (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  obtain ⟨K, hK, hK'⟩ :=
    exists_norm_iteratedFDeriv_le_of_le hc hb_per.isPeriodic_acceleration 2
  refine ⟨n * (1 + 4 * K), by positivity, fun a ha x => ?_⟩
  have hga : ContDiff ℝ 2 (∇ a) :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp (ha.fderiv_right (by norm_num))
  have hac : ContDiff ℝ 2 (fun x' => a x' • acceleration b x') :=
    (ha.of_le (by norm_num)).smul (hc.of_le (by simp))
  have hF : ContDiff ℝ 2 (fun x' => ∇ a x' + a x' • acceleration b x') := hga.add hac
  -- `|D²ₓ F| ≤ |D³ₓ a| + |a| |D²c| + 2 |∇ₓ a| |Dc| + |D²ₓ a| |c|`
  have hD2F : ‖iteratedFDeriv ℝ 2 (fun x' => ∇ a x' + a x' • acceleration b x') x‖ ≤
      ‖iteratedFDeriv ℝ 3 a x‖
        + (|a x| * K + 2 * ‖∇ a x‖ * K + ‖iteratedFDeriv ℝ 2 a x‖ * K) := by
    rw [fun_iteratedFDeriv_add_apply hga.contDiffAt hac.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · exact (LinearIsometryEquiv.norm_iteratedFDeriv_comp_left
        (InnerProductSpace.toDual ℝ (Vec n)).symm (fderiv ℝ a) x 2).trans
        norm_iteratedFDeriv_fderiv
    · have h := norm_iteratedFDeriv_smul_le ha (hc.of_le (by simp)) x (n := 2) (by norm_num)
      norm_num [Finset.sum_range_succ] at h
      have k₀ : ‖iteratedFDeriv ℝ (2 - 0) (acceleration b) x‖ ≤ K := hK' 2 le_rfl x
      have k₁ : ‖iteratedFDeriv ℝ (2 - 1) (acceleration b) x‖ ≤ K := hK' 1 (by norm_num) x
      have k₂ : ‖iteratedFDeriv ℝ (2 - 2) (acceleration b) x‖ ≤ K := hK' 0 (by norm_num) x
      have hDa : ‖fderiv ℝ a x‖ ≤ ‖∇ a x‖ := (norm_gradient_eq a x).ge
      refine h.trans ?_
      gcongr
  -- `∇ₓ(∇ₓ·F) = ∑ᵢ πᵢ ∘ ∂ᵢ DF`, so `|∇ₓ(G a)| ≤ n |D²ₓ F|`
  choose T hT hT_le using fun i : Fin n =>
    exists_hasFDerivAt_fderiv_apply hF x (EuclideanSpace.single i 1)
  have hG : HasFDerivAt (fun x' => ∑ i, fderiv ℝ (fun x' => ∇ a x' + a x' • acceleration b x')
      x' (EuclideanSpace.single i 1) i) (∑ i, (EuclideanSpace.proj i).comp (T i)) x :=
    HasFDerivAt.fun_sum fun i _ => hasFDerivAt_coord (hT i) i
  have hGe : diffusionOperator b a = fun x' => ∑ i, fderiv ℝ
      (fun x' => ∇ a x' + a x' • acceleration b x') x' (EuclideanSpace.single i 1) i := rfl
  rw [hGe, norm_gradient_eq, hG.fderiv]
  have hsum : ‖∑ i, (EuclideanSpace.proj i).comp (T i)‖ ≤
      n * ‖iteratedFDeriv ℝ 2 (fun x' => ∇ a x' + a x' • acceleration b x') x‖ := by
    calc ‖∑ i, (EuclideanSpace.proj i).comp (T i)‖
        ≤ ∑ i, ‖(EuclideanSpace.proj i).comp (T i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖iteratedFDeriv ℝ 2 (fun x' => ∇ a x' + a x' • acceleration b x') x‖ :=
        Finset.sum_le_sum fun i _ => (norm_proj_comp_le i (T i)).trans
          ((hT_le i).trans_eq (by rw [norm_single_one, mul_one]))
      _ = n * ‖iteratedFDeriv ℝ 2 (fun x' => ∇ a x' + a x' • acceleration b x') x‖ := by
        simp
  calc _ ≤ n * ‖iteratedFDeriv ℝ 2 (fun x' => ∇ a x' + a x' • acceleration b x') x‖ := hsum
    _ ≤ n * (‖iteratedFDeriv ℝ 3 a x‖
          + (|a x| * K + 2 * ‖∇ a x‖ * K + ‖iteratedFDeriv ℝ 2 a x‖ * K)) := by gcongr
    _ ≤ n * ((1 + 4 * K) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)) := by
        gcongr
        exact arith_diffusion (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) hK
    _ = n * (1 + 4 * K) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by ring

/-- **The gradient of `G u` by the `H³` norm** `eq:grad-G-by-H3` (graph node
`lem:stationary-residual-gradient-bound#by-H3`, l.3396–3406), squared: there is `C`, depending
only on `n` and `b`, such that for every smooth periodic density `a`,
`‖∇ₓ(G a)‖²_{L²} ≤ C ‖a‖²_{H³}`, where
`‖a‖²_{H³} = ‖D³ₓ a‖²_{L²} + ‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²}`. The proof squares the
pointwise bound `exists_norm_gradient_diffusionOperator_le`, with
`(s₁ + s₂ + s₃ + s₄)² ≤ 4 (s₁² + s₂² + s₃² + s₄²)`, and integrates it over `𝕋ⁿ`. -/
theorem exists_integral_norm_gradient_diffusionOperator_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∫ x, ‖∇ (diffusionOperator b a) x‖ ^ 2 ∂torusVolume ≤
        C * (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
  obtain ⟨C, hC, hG⟩ := exists_norm_gradient_diffusionOperator_le hb hb_per
  refine ⟨4 * C ^ 2, by positivity, fun a ha _ => ?_⟩
  -- every function in the bound is continuous, hence square integrable on the unit cube
  have i3 : Integrable (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous
      (ha.continuous_iteratedFDeriv (m := 3) (by simp)).norm).integrable_sq
  have i2 : Integrable (fun x => ‖iteratedFDeriv ℝ 2 a x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous
      (ha.continuous_iteratedFDeriv (m := 2) (by simp)).norm).integrable_sq
  have i1 : Integrable (fun x => ‖∇ a x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous (continuous_gradient (ha.of_le (by simp))).norm).integrable_sq
  have i0 : Integrable (fun x => a x ^ 2) torusVolume :=
    (memLp_torus_of_continuous ha.continuous).integrable_sq
  have i32 : Integrable
      (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2) torusVolume :=
    i3.add i2
  have i321 : Integrable (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
      + ‖∇ a x‖ ^ 2) torusVolume := i32.add i1
  have i3210 : Integrable (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
      + ‖∇ a x‖ ^ 2 + a x ^ 2) torusVolume := i321.add i0
  -- the squared pointwise bound
  have hpt : ∀ x, ‖∇ (diffusionOperator b a) x‖ ^ 2 ≤
      4 * C ^ 2 * (‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
        + ‖∇ a x‖ ^ 2 + a x ^ 2) := by
    intro x
    have h := hG a (ha.of_le (by simp)) x
    rw [← sq_abs (a x)]
    have h0 : 0 ≤ ‖∇ (diffusionOperator b a) x‖ := norm_nonneg _
    calc ‖∇ (diffusionOperator b a) x‖ ^ 2
        ≤ (C * (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = C ^ 2 * (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2 := by
          ring
      _ ≤ C ^ 2 * (4 * (‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
            + ‖∇ a x‖ ^ 2 + |a x| ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg (‖iteratedFDeriv ℝ 3 a x‖ - ‖iteratedFDeriv ℝ 2 a x‖),
            sq_nonneg (‖iteratedFDeriv ℝ 3 a x‖ - ‖∇ a x‖),
            sq_nonneg (‖iteratedFDeriv ℝ 3 a x‖ - |a x|),
            sq_nonneg (‖iteratedFDeriv ℝ 2 a x‖ - ‖∇ a x‖),
            sq_nonneg (‖iteratedFDeriv ℝ 2 a x‖ - |a x|), sq_nonneg (‖∇ a x‖ - |a x|)]
      _ = 4 * C ^ 2 * (‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
            + ‖∇ a x‖ ^ 2 + |a x| ^ 2) := by ring
  calc ∫ x, ‖∇ (diffusionOperator b a) x‖ ^ 2 ∂torusVolume
      ≤ ∫ x, 4 * C ^ 2 * (‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
          + ‖∇ a x‖ ^ 2 + a x ^ 2) ∂torusVolume :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (i3210.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 4 * C ^ 2 * (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
        rw [integral_const_mul, integral_add i321 i0, integral_add i32 i1, integral_add i3 i2]

end StationaryKFP
