/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.DifferentiatedEquation
import StationaryKFP.Macroscopic.DriftCancellation
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.StationaryBounds
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.HessianIdentity
import StationaryKFP.Torus.L2NormIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The `H²` and `H³` estimates for the stationary density

The lemma `lem:stationary-H3-estimate` of `main-ndim-projection.tex` (commit `1f1676f`,
l.3016–3031, proof l.3033–3241) and its two steps. For `n ≥ 2`, smooth
periodic `b` with `∇ₓ·b = 0`, `0 < ε ≤ 1` and the normalized smooth solution `u` of
`eq:stationary-approx` (l.228–231), with `c = (D_x b) b` (l.160–163), this module proves:
* `exists_divergence_smul_acceleration_sq_le` and
  `exists_partial_divergence_smul_acceleration_sq_le`, the pointwise bounds
  `(∇ₓ·(cu))² ≤ C (|∇ₓu|² + u²)` (l.3055–3056) and
  `(∂ₖ∇ₓ·(cu))² ≤ C (|D²ₓu|² + |∇ₓu|² + u²)` (l.3157–3189), for every `C¹`, resp. `C²`,
  function `u`;
* `exists_mul_integral_sum_sq_second_partials_le`, Step 1 (graph node
  `lem:stationary-H3-estimate#second-derivatives`, l.3035–3062): `ε ‖Δₓu‖²_{L²} ≤ C_b` and
  `ε ‖D²ₓu‖²_{L²} ≤ C_b` (`eq:u-H2-eps`);
* `exists_integral_sum_sq_third_partials_le_div_sq`, Step 2 (graph node
  `lem:stationary-H3-estimate#third-derivatives`, l.3064–3240): `ε ‖Δₓ∂ₖu‖²_{L²} ≤ C_b ε⁻¹` for
  every `k`, and `‖D³ₓu‖²_{L²} ≤ C_b ε⁻²` (`eq:stationary-H3-estimate`, squared);
* `exists_stationary_h3_estimate`, the lemma: `eq:u-H2-eps` and `eq:stationary-H3-estimate`.
Each constant is chosen before `ε` and `u` and depends only on `n` and `b`. Squared `L²` norms
are real integrals over `torusVolume`, and `|D²ₓu|² = Σᵢⱼ (∂ᵢ∂ⱼu)²` and
`|D³ₓu|² = Σᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)²` are Frobenius norms (l.450), written with iterated `fderiv` at the
coordinate vectors. The source's bound `‖D³ₓu‖_{L²} ≤ C_b ε⁻¹` is stated squared.

The routes are the source's.
* The pointwise bounds. `∇ₓ·(cu) = c·∇ₓu + u ∇ₓ·c` (`divergence_smul`), and the product rule
  gives `∂ₖ∇ₓ·(cu) = c·∂ₖ∇ₓu + (∂ₖc)·∇ₓu + u ∂ₖ(∇ₓ·c) + (∇ₓ·c) ∂ₖu`, the four terms of
  l.3158–3170. The coefficients `c`, `D c`, `∇ₓ·c` and `D(∇ₓ·c)` are continuous and periodic,
  hence bounded (`IsPeriodic.exists_norm_le`), and `|∂ₖ∇ₓu|² = Σᵢ (∂ₖ∂ᵢu)²` is one row of the
  Frobenius sum of `D²ₓu`.
* Step 1. At every point `b·∇ₓu = εΔₓu + ε∇ₓ·(cu)` (`inner_gradient_eq_mul_divergence`, read
  with `divergence_add` and `laplacian_eq_divergence_gradient`). Multiplying by `Δₓu` and using
  Young's inequality `−ε ∇ₓ·(cu) Δₓu ≤ (ε/2)((∇ₓ·(cu))² + (Δₓu)²)` at every point gives
  `ε ∫ (Δₓu)² ≤ 2 ∫ b·∇ₓu Δₓu + ε ∫ (∇ₓ·(cu))²`. The drift cancellation
  `abs_integral_inner_gradient_mul_laplacian_le` (graph node
  `lem:stationary-H3-estimate#drift-cancellation`) bounds the first integral by
  `C ‖∇ₓu‖²_{L²}`, and the first pointwise bound bounds the second by `C (‖∇ₓu‖² + ‖u‖²)`. Of
  `thm:stationary-bounds`, `eq:u-H1` gives `‖∇ₓu‖²_{L²} ≤ C`
  (`exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity`) and `eq:u-upper` with
  `u > 0` gives `‖u‖²_{L²} ≤ C` (`exists_forall_le_of_isCorrectedStationaryDensity`); `ε ≤ 1`
  closes the bound. On the flat torus `∫ |D²ₓu|² = ∫ (Δₓu)²`
  (`integral_sum_sq_second_partials_eq_integral_sq_laplacian`, graph node
  `ext:fourier-torus`).
* Step 2. For `uₖ = ∂ₖu` (smooth and periodic), the differentiated equation
  `b·∇ₓuₖ = εΔₓuₖ + ε∂ₖ∇ₓ·(cu) − (∂ₖb)·∇ₓu`
  (`IsCorrectedStationaryDensity.inner_gradient_partial_eq`, graph node
  `lem:stationary-H3-estimate#differentiated-equation`), multiplied by `ε Δₓuₖ`
  (`eq:H3-test-identity`), and Young's inequalities at every point give
  `ε² ∫ (Δₓuₖ)² ≤ 2ε ∫ b·∇ₓuₖ Δₓuₖ + 2ε² ∫ (∂ₖ∇ₓ·(cu))² + 2 ∫ ((∂ₖb)·∇ₓu)²`. The drift
  cancellation with `w = uₖ` and `|∇ₓuₖ|² = Σᵢ (∂ᵢ∂ₖu)² ≤ |D²ₓu|²` bound the first term by
  `C ε ‖D²ₓu‖²_{L²} ≤ C` (Step 1, `eq:H3-drift-bound`); the second pointwise bound, Step 1,
  `thm:stationary-bounds` and `ε ≤ 1` bound the second (`eq:H3-c-bound`); `|D b| ≤ C` and
  `eq:u-H1` bound the third (`eq:H3-db-bound`). So `ε ‖Δₓuₖ‖²_{L²} ≤ C ε⁻¹`, and summing over `k`
  with `integral_sum_sq_third_partials_eq_sum_integral_sq_laplacian` (`ext:fourier-torus`)
  gives `‖D³ₓu‖²_{L²} ≤ C ε⁻²`. The source applies Young's inequality to the integrals,
  with the weights `ε/4` (l.3142–3223); applying it at every point before integrating gives the
  same bounds.
Integrability over the cell comes from continuity (`integrable_torusVolume_of_continuous`), and
`torusL2Norm` is read as a real integral with `Torus/L2NormIntegral`.

The smoothness, the periodicity and the normalization of the solution `u` are part of the frozen
solution class `IsCorrectedStationaryDensity` (`Defs`); this replaces the steps' edges to
`sec:intro.stationary-densities#approx-smooth`. Its positivity, used for `‖u‖²_{L²} ≤ C`, is the
proved `IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman
theorem, the strong maximum principle, elliptic regularity, or the existence or uniqueness of
the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Calculus helpers -/

/-- The derivative of `y ↦ H(y) v` for an operator-valued `H`: `∂_a (H v) = (∂_a H) v`. -/
private theorem fderiv_clm_apply_const_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Vec n → E →L[ℝ] F}
    {x : Vec n} (hH : DifferentiableAt ℝ H x) (v : E) (a : Vec n) :
    fderiv ℝ (fun y => H y v) x a = fderiv ℝ H x a v := by
  rw [(hH.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

/-- The gradient of a `C²` function is `C¹`. -/
private theorem contDiff_one_gradient_of_contDiff_two {u : Vec n → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (∇ u) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp (hu.fderiv_right (by norm_num))

/-- The Laplacian of a `C²` function is continuous. -/
private theorem continuous_laplacian_of_contDiff_two {w : Vec n → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (Δ w) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ w)) :=
    (hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  rw [show Δ w = fun x => ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) from funext (laplacian_eq_sum w)]
  exact continuous_finsetSum _ fun j _ =>
    (hD2.clm_apply continuous_const).clm_apply continuous_const

/-- The divergence of a smooth vector field is smooth. -/
private theorem contDiff_divergence_of_contDiff {F : Vec n → Vec n} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (divergence F) := by
  show ContDiff ℝ ∞ fun x => ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp
    ((contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const)

/-- The divergence of a `C¹` vector field is continuous. -/
private theorem continuous_divergence_of_contDiff_one {F : Vec n → Vec n}
    (hF : ContDiff ℝ 1 F) : Continuous (divergence F) := by
  show Continuous fun x => ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The divergence of a periodic vector field is periodic. -/
private theorem isPeriodic_divergence_of_isPeriodic {F : Vec n → Vec n} (hF : IsPeriodic F) :
    IsPeriodic (divergence F) := fun z x => by
  show ∑ i, fderiv ℝ F (x + latticeVec z) (EuclideanSpace.single i 1) i =
    ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  rw [isPeriodic_fderiv hF z x]

/-- The coordinates of `∂_v ∇u` are second derivatives: `(∂_v ∇u)ᵢ = D²u(v, eᵢ)`. -/
private theorem fderiv_gradient_apply_coord {u : Vec n → ℝ} (hu : ContDiff ℝ 2 u)
    (x v : Vec n) (i : Fin n) :
    fderiv ℝ (∇ u) x v i = fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single i 1) := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₁ := hasFDerivAt_coord
    (((contDiff_one_gradient_of_contDiff_two hu).differentiable one_ne_zero) x).hasFDerivAt i
  have hcoord : (fun y => (∇ u y) i) = fun y => fderiv ℝ u y (EuclideanSpace.single i 1) :=
    funext fun y => gradient_apply u y i
  rw [hcoord] at h₁
  have h₂ := hasFDerivAt_fderiv_apply ((hDu.differentiable one_ne_zero) x)
    (EuclideanSpace.single i 1)
  have h₃ := congrArg (fun L : Vec n →L[ℝ] ℝ => L v) (h₁.unique h₂)
  simpa using h₃

/-- `|∂ₖ∇u|² = Σᵢ D²u(eₖ, eᵢ)²`, one row of the Frobenius sum of `D²u`. -/
private theorem norm_fderiv_gradient_single_sq_le {u : Vec n → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Vec n) (k : Fin n) :
    ‖fderiv ℝ (∇ u) x (EuclideanSpace.single k 1)‖ ^ 2 ≤
      ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [fderiv_gradient_apply_coord hu]
  exact Finset.single_le_sum (f := fun i => ∑ j, (fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ k)

/-- `|∇ ∂ₖu|² = Σᵢ D²u(eᵢ, eₖ)²`, at most the Frobenius sum of `D²u`. -/
private theorem norm_gradient_fderiv_single_sq_le {u : Vec n → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Vec n) (k : Fin n) :
    ‖∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x‖ ^ 2 ≤
      ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [gradient_apply, fderiv_clm_apply_const_apply hd]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun j => (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)

/-- `‖L eₖ‖ ≤ ‖L‖` for a continuous linear map `L` and a coordinate vector `eₖ`. -/
private theorem norm_apply_single_le_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec n →L[ℝ] F) (k : Fin n) : ‖L (EuclideanSpace.single k 1)‖ ≤ ‖L‖ :=
  (L.le_opNorm _).trans_eq (by simp)

/-- A partial derivative is bounded by the gradient: `|∂ₖu(x)| ≤ |∇u(x)|`. -/
private theorem abs_fderiv_single_le_norm_gradient (u : Vec n → ℝ) (x : Vec n) (k : Fin n) :
    |fderiv ℝ u x (EuclideanSpace.single k 1)| ≤ ‖∇ u x‖ := by
  rw [← gradient_apply, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

/-! ### Real inequalities -/

/-- `⟪a, v⟫² ≤ M² |v|²` when `|a| ≤ M`. -/
private theorem inner_sq_le_sq_mul_norm_sq {a : Vec n} {M : ℝ} (ha : ‖a‖ ≤ M) (v : Vec n) :
    ⟪a, v⟫ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
  have h : |⟪a, v⟫| ≤ M * ‖v‖ :=
    (abs_real_inner_le_norm a v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg v))
  calc ⟪a, v⟫ ^ 2 = |⟪a, v⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (M * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = M ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _

/-- `a² ≤ M²` when `|a| ≤ M`. -/
private theorem sq_le_sq_of_abs_le {a M : ℝ} (ha : |a| ≤ M) : a ^ 2 ≤ M ^ 2 :=
  (sq_abs a).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ha 2)

/-- `(a₁ + a₂ + (a₃ + a₄))² ≤ 4 (a₁² + a₂² + a₃² + a₄²)`. -/
private theorem add_add_add_sq_le (a₁ a₂ a₃ a₄ : ℝ) :
    (a₁ + a₂ + (a₃ + a₄)) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  linear_combination sq_nonneg (a₁ - a₂) + sq_nonneg (a₁ - a₃) + sq_nonneg (a₁ - a₄) +
    sq_nonneg (a₂ - a₃) + sq_nonneg (a₂ - a₄) + sq_nonneg (a₃ - a₄)

/-! ### The pointwise bounds -/

/-- The coefficients of `∇ₓ·(c u)` and of its first derivatives are bounded: there is `M ≥ 0`
with `|c| ≤ M`, `|D c| ≤ M`, `|∇ₓ·c| ≤ M` and `|D(∇ₓ·c)| ≤ M` everywhere. -/
private theorem exists_acceleration_coeff_bounds {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖acceleration b x‖ ≤ M ∧ ‖fderiv ℝ (acceleration b) x‖ ≤ M ∧
      |divergence (acceleration b) x| ≤ M ∧
        ‖fderiv ℝ (divergence (acceleration b)) x‖ ≤ M := by
  have hc := contDiff_acceleration hb
  have hc_per := hb_per.isPeriodic_acceleration
  have hd := contDiff_divergence_of_contDiff hc
  have hd_per := isPeriodic_divergence_of_isPeriodic hc_per
  obtain ⟨M₀, hM₀⟩ := hc_per.exists_norm_le hc.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (isPeriodic_fderiv hc_per).exists_norm_le (hc.continuous_fderiv (by simp))
  obtain ⟨M₂, hM₂⟩ := hd_per.exists_norm_le hd.continuous
  obtain ⟨M₃, hM₃⟩ :=
    (isPeriodic_fderiv hd_per).exists_norm_le (hd.continuous_fderiv (by simp))
  refine ⟨max (max M₀ M₁) (max M₂ M₃), (norm_nonneg _).trans ((hM₀ 0).trans
    ((le_max_left _ _).trans (le_max_left _ _))), fun x => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hM₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hM₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [← Real.norm_eq_abs]
    exact (hM₂ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM₃ x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **A pointwise bound for `∇ₓ·(cu)`** (used in Step 1 of the proof of
`lem:stationary-H3-estimate`, graph node `lem:stationary-H3-estimate#second-derivatives`,
l.3055–3056): there is `C ≥ 0`, depending only on `n` and `b`, such that
`(∇ₓ·(c u))(x)² ≤ C (|∇ₓu(x)|² + u(x)²)` for every `C¹` function `u` and every `x`. Here
`∇ₓ·(cu) = c·∇ₓu + u ∇ₓ·c`, and `c` and `∇ₓ·c` are bounded. -/
theorem exists_divergence_smul_acceleration_sq_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec n → ℝ, ContDiff ℝ 1 u → ∀ x : Vec n,
      divergence (fun x' => u x' • acceleration b x') x ^ 2 ≤ C * (‖∇ u x‖ ^ 2 + u x ^ 2) := by
  obtain ⟨M, -, hM⟩ := exists_acceleration_coeff_bounds hb hb_per
  refine ⟨2 * M ^ 2, by positivity, fun u hu x => ?_⟩
  obtain ⟨hc, -, hd, -⟩ := hM x
  rw [divergence_smul ((hu.differentiable one_ne_zero) x)
    (((contDiff_acceleration hb).differentiable (by simp)) x)]
  have h₁ := inner_sq_le_sq_mul_norm_sq hc (∇ u x)
  have h₂ := mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hd) (sq_nonneg (u x))
  have h₃ : (⟪acceleration b x, ∇ u x⟫ + u x * divergence (acceleration b) x) ^ 2 ≤
      2 * (⟪acceleration b x, ∇ u x⟫ ^ 2 + u x ^ 2 * divergence (acceleration b) x ^ 2) := by
    linear_combination sq_nonneg (⟪acceleration b x, ∇ u x⟫ - u x * divergence (acceleration b) x)
  linarith

/-- **A pointwise bound for `∂ₖ∇ₓ·(cu)`** (Step 2 of the proof of `lem:stationary-H3-estimate`,
graph node `lem:stationary-H3-estimate#third-derivatives`, l.3157–3189): there is `C ≥ 0`,
depending only on `n` and `b`, such that
`(∂ₖ∇ₓ·(c u))(x)² ≤ C (Σᵢⱼ (∂ᵢ∂ⱼu(x))² + |∇ₓu(x)|² + u(x)²)` for every `C²` function `u`, every
`k` and every `x`. Here `∂ₖ∇ₓ·(cu) = c·∂ₖ∇ₓu + (∂ₖc)·∇ₓu + u ∂ₖ(∇ₓ·c) + (∇ₓ·c) ∂ₖu`
(l.3158–3170), and `c`, `D c`, `∇ₓ·c` and `D(∇ₓ·c)` are bounded. -/
theorem exists_partial_divergence_smul_acceleration_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec n → ℝ, ContDiff ℝ 2 u → ∀ (k : Fin n) (x : Vec n),
      fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
          (EuclideanSpace.single k 1) ^ 2 ≤
        C * (∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) ^ 2 + ‖∇ u x‖ ^ 2 + u x ^ 2) := by
  obtain ⟨M, -, hM⟩ := exists_acceleration_coeff_bounds hb hb_per
  refine ⟨8 * M ^ 2, by positivity, fun u hu k x => ?_⟩
  obtain ⟨hc0, hc1, hd0, hd1⟩ := hM x
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hd : ContDiff ℝ ∞ (divergence (acceleration b)) := contDiff_divergence_of_contDiff hc
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hcx : DifferentiableAt ℝ (acceleration b) x := (hc.differentiable (by simp)) x
  have hgx : DifferentiableAt ℝ (∇ u) x :=
    ((contDiff_one_gradient_of_contDiff_two hu).differentiable one_ne_zero) x
  have hux : DifferentiableAt ℝ u x := (hu1.differentiable one_ne_zero) x
  have hdx : DifferentiableAt ℝ (divergence (acceleration b)) x :=
    (hd.differentiable (by simp)) x
  -- `∇ₓ·(u c) = ⟪c, ∇ₓu⟫ + u ∇ₓ·c`, as functions
  have hfun : (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') =
      fun x' => ⟪acceleration b x', ∇ u x'⟫ + u x' * divergence (acceleration b) x' :=
    funext fun x' => divergence_smul ((hu1.differentiable one_ne_zero) x')
      ((hc.differentiable (by simp)) x')
  -- the product rule (l.3158–3170)
  have hderiv : fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
        (EuclideanSpace.single k 1) =
      ⟪acceleration b x, fderiv ℝ (∇ u) x (EuclideanSpace.single k 1)⟫ +
        ⟪fderiv ℝ (acceleration b) x (EuclideanSpace.single k 1), ∇ u x⟫ +
        (u x * fderiv ℝ (divergence (acceleration b)) x (EuclideanSpace.single k 1) +
          divergence (acceleration b) x * fderiv ℝ u x (EuclideanSpace.single k 1)) := by
    rw [hfun, fderiv_fun_add (hcx.inner ℝ hgx) (hux.fun_mul hdx),
      add_apply, fderiv_inner_apply ℝ hcx hgx, fderiv_fun_mul hux hdx]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hderiv]
  have hF0 : 0 ≤ ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h₁ := (inner_sq_le_sq_mul_norm_sq hc0
    (fderiv ℝ (∇ u) x (EuclideanSpace.single k 1))).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_gradient_single_sq_le hu x k) (sq_nonneg M))
  have h₂ := inner_sq_le_sq_mul_norm_sq ((norm_apply_single_le_norm _ k).trans hc1) (∇ u x)
  have hdk : |fderiv ℝ (divergence (acceleration b)) x (EuclideanSpace.single k 1)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_apply_single_le_norm _ k).trans hd1
  have h₃ := mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hdk) (sq_nonneg (u x))
  have h₄ := mul_le_mul (sq_le_sq_of_abs_le hd0)
    (sq_le_sq_of_abs_le (abs_fderiv_single_le_norm_gradient u x k)) (sq_nonneg _) (sq_nonneg M)
  have h₅ := add_add_add_sq_le ⟪acceleration b x, fderiv ℝ (∇ u) x (EuclideanSpace.single k 1)⟫
    ⟪fderiv ℝ (acceleration b) x (EuclideanSpace.single k 1), ∇ u x⟫
    (u x * fderiv ℝ (divergence (acceleration b)) x (EuclideanSpace.single k 1))
    (divergence (acceleration b) x * fderiv ℝ u x (EuclideanSpace.single k 1))
  have h₆ := mul_nonneg (sq_nonneg M) hF0
  have h₇ := mul_nonneg (sq_nonneg M) (sq_nonneg (u x))
  linarith

/-! ### Integrals over the cell -/

/-- Integrating `f ≤ C (g₁ + g₂)` over the cell, for continuous `f`, `g₁` and `g₂`. -/
private theorem integral_le_mul_integral_add {f g₁ g₂ : Vec n → ℝ} (hf : Continuous f)
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) {C : ℝ} (hle : ∀ x, f x ≤ C * (g₁ x + g₂ x)) :
    ∫ x, f x ∂torusVolume ≤ C * (∫ x, g₁ x ∂torusVolume + ∫ x, g₂ x ∂torusVolume) := by
  calc ∫ x, f x ∂torusVolume ≤ ∫ x, C * (g₁ x + g₂ x) ∂torusVolume :=
        integral_mono (integrable_torusVolume_of_continuous hf)
          (integrable_torusVolume_of_continuous (continuous_const.fun_mul (h₁.fun_add h₂))) hle
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_torusVolume_of_continuous h₁)
          (integrable_torusVolume_of_continuous h₂)]

/-- Integrating `f ≤ C (g₁ + g₂ + g₃)` over the cell, for continuous `f`, `g₁`, `g₂` and `g₃`. -/
private theorem integral_le_mul_integral_add_add {f g₁ g₂ g₃ : Vec n → ℝ} (hf : Continuous f)
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃) {C : ℝ}
    (hle : ∀ x, f x ≤ C * (g₁ x + g₂ x + g₃ x)) :
    ∫ x, f x ∂torusVolume ≤ C * (∫ x, g₁ x ∂torusVolume + ∫ x, g₂ x ∂torusVolume +
      ∫ x, g₃ x ∂torusVolume) := by
  rw [← integral_add (integrable_torusVolume_of_continuous h₁)
    (integrable_torusVolume_of_continuous h₂)]
  exact integral_le_mul_integral_add hf (h₁.fun_add h₂) h₃ hle

/-- **The drift bound** with a nonnegative constant: `∫ b·∇w Δw ≤ K ∫ |∇w|²` for every smooth
periodic `w` (`abs_integral_inner_gradient_mul_laplacian_le`, the first inequality of
`eq:H3-drift-bound`, with `‖∇w‖²_{L²}` as a real integral). -/
private theorem exists_integral_inner_gradient_mul_laplacian_le_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w →
      ∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume ≤ K * ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume := by
  obtain ⟨C, hC⟩ := abs_integral_inner_gradient_mul_laplacian_le hb hb_per hb_div
  refine ⟨max C 0, le_max_right _ _, fun w hw hw_per => ?_⟩
  have hg : Continuous (∇ w) := continuous_gradient (contDiff_infty.1 hw 1)
  have h2 : (torusL2Norm (∇ w)).toReal ^ 2 = ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume := by
    rw [← ENNReal.toReal_pow, torusL2Norm_sq_eq_ofReal_integral hg,
      ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
  calc ∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume
      ≤ |∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume| := le_abs_self _
    _ ≤ C * (torusL2Norm (∇ w)).toReal ^ 2 := hC w hw hw_per
    _ ≤ max C 0 * (torusL2Norm (∇ w)).toReal ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ = max C 0 * ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume := by rw [h2]

/-- The bounds of `thm:stationary-bounds` that both steps use: `∫ |∇ₓu|² ≤ C` (`eq:u-H1`) and
`∫ u² ≤ C` (from `0 < u ≤ C_b`, `eq:u-uniform-positive`), for every `ε > 0`. -/
private theorem exists_integral_norm_gradient_sq_le_and_integral_sq_le (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume ≤ C ∧ ∫ x, u x ^ 2 ∂torusVolume ≤ C := by
  obtain ⟨C₀, -, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨C₁, hC₁⟩ :=
    exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  refine ⟨(C₁ : ℝ) ^ 2 + C₀ ^ 2, by positivity, fun ε hε u hu => ⟨?_, ?_⟩⟩
  · have h := integral_norm_sq_le_of_torusL2Norm_le
      (continuous_gradient (contDiff_infty.1 hu.1 1)) C₁.coe_nonneg
      ((hC₁ ε hε u hu).trans_eq ENNReal.ofReal_coe_nnreal.symm)
    linarith [sq_nonneg C₀]
  · have hint : ∫ x, u x ^ 2 ∂torusVolume ≤ ∫ _x, C₀ ^ 2 ∂torusVolume :=
      integral_mono (integrable_torusVolume_of_continuous (hu.1.continuous.fun_pow 2))
        (integrable_const (C₀ ^ 2)) fun x =>
          pow_le_pow_left₀ (hu.pos hb hb_per hε x).le (hle ε hε u hu x) 2
    have hvol : (torusVolume : Measure (Vec n)).real Set.univ = 1 := by
      rw [measureReal_restrict_apply_univ, measureReal_def, volume_unitCube, ENNReal.toReal_one]
    rw [integral_const, hvol, one_smul] at hint
    linarith [sq_nonneg (C₁ : ℝ)]

/-! ### Step 1: the second derivatives -/

/-- The energy inequality of Step 1: if `b·∇w = εΔw + εP` at every point, with `ε ≥ 0`, then
`ε ∫ (Δw)² ≤ 2 ∫ b·∇w Δw + ε ∫ P²`, by `−εPΔw ≤ (ε/2)(P² + (Δw)²)`. -/
private theorem mul_integral_sq_laplacian_le_of_eq {b : Vec n → Vec n} (hb : Continuous b)
    {w P : Vec n → ℝ} (hw : ContDiff ℝ 2 w) (hP : Continuous P) {ε : ℝ} (hε : 0 ≤ ε)
    (heq : ∀ x, ⟪b x, ∇ w x⟫ = ε * Δ w x + ε * P x) :
    ε * ∫ x, Δ w x ^ 2 ∂torusVolume ≤
      2 * ∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume + ε * ∫ x, P x ^ 2 ∂torusVolume := by
  have hΔ : Continuous (Δ w) := continuous_laplacian_of_contDiff_two hw
  have ht : Continuous fun x => ⟪b x, ∇ w x⟫ * Δ w x :=
    (hb.inner (continuous_gradient (hw.of_le (by norm_num)))).fun_mul hΔ
  have hpt : ∀ x, ε * Δ w x ^ 2 ≤ 2 * (⟪b x, ∇ w x⟫ * Δ w x) + ε * P x ^ 2 := fun x => by
    linear_combination (-2 * Δ w x) * heq x + mul_nonneg hε (sq_nonneg (Δ w x + P x))
  have h₁ : Continuous fun x => ε * Δ w x ^ 2 := continuous_const.fun_mul (hΔ.fun_pow 2)
  have h₂ : Continuous fun x => 2 * (⟪b x, ∇ w x⟫ * Δ w x) := continuous_const.fun_mul ht
  have h₃ : Continuous fun x => ε * P x ^ 2 := continuous_const.fun_mul (hP.fun_pow 2)
  calc ε * ∫ x, Δ w x ^ 2 ∂torusVolume = ∫ x, ε * Δ w x ^ 2 ∂torusVolume :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x, (2 * (⟪b x, ∇ w x⟫ * Δ w x) + ε * P x ^ 2) ∂torusVolume :=
        integral_mono (integrable_torusVolume_of_continuous h₁)
          (integrable_torusVolume_of_continuous (h₂.fun_add h₃)) hpt
    _ = _ := by
        rw [integral_add (integrable_torusVolume_of_continuous h₂)
            (integrable_torusVolume_of_continuous h₃), integral_const_mul, integral_const_mul]

/-- `ε ‖Δₓu‖²_{L²} ≤ C` (Step 1, l.3035–3060). -/
private theorem exists_mul_integral_sq_laplacian_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u → ε * ∫ x, (Δ u x) ^ 2 ∂torusVolume ≤ C := by
  obtain ⟨K, hK, hdrift⟩ := exists_integral_inner_gradient_mul_laplacian_le_mul hb hb_per hb_div
  obtain ⟨CP, hCP, hpt⟩ := exists_divergence_smul_acceleration_sq_le hb hb_per
  obtain ⟨CB, hCB, hbds⟩ :=
    exists_integral_norm_gradient_sq_le_and_integral_sq_le hn hb hb_per hb_div
  refine ⟨2 * K * CB + CP * (CB + CB), by positivity, fun ε hε hε1 u hu => ?_⟩
  obtain ⟨hG, hU⟩ := hbds ε hε u hu
  have hus : ContDiff ℝ ∞ u := hu.1
  have hu1 : ContDiff ℝ 1 u := contDiff_infty.1 hus 1
  have huc : ContDiff ℝ ∞ fun x'' => u x'' • acceleration b x'' :=
    hus.smul (contDiff_acceleration hb)
  have hp : Continuous fun x => divergence (fun x'' => u x'' • acceleration b x'') x :=
    continuous_divergence_of_contDiff_one (contDiff_infty.1 huc 1)
  -- the equation `b·∇ₓu = εΔₓu + ε∇ₓ·(cu)` at every point (l.3036–3037)
  have heq : ∀ x, ⟪b x, ∇ u x⟫ =
      ε * Δ u x + ε * divergence (fun x'' => u x'' • acceleration b x'') x := fun x => by
    rw [inner_gradient_eq_mul_divergence hb hb_div hu x,
      divergence_add ((contDiff_gradient hus).differentiable (by simp) x)
        (huc.differentiable (by simp) x),
      ← laplacian_eq_divergence_gradient hus x, mul_add]
  have hE := mul_integral_sq_laplacian_le_of_eq hb.continuous (contDiff_infty.1 hus 2) hp hε.le heq
  -- the drift cancellation (l.3039–3044) and `‖∇ₓ·(cu)‖²_{L²} ≤ C` (l.3055–3056)
  have hD := hdrift u hus hu.2.1
  have hB := integral_le_mul_integral_add (hp.fun_pow 2)
    ((continuous_gradient hu1).norm.fun_pow 2) (hus.continuous.fun_pow 2) fun x => hpt u hu1 x
  have hB0 : 0 ≤ ∫ x, divergence (fun x'' => u x'' • acceleration b x'') x ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  have h₁ := mul_le_of_le_one_left hB0 hε1
  have h₂ := mul_le_mul_of_nonneg_left hG hK
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add hG hU) hCP
  linarith

/-- **Step 1 of the proof of `lem:stationary-H3-estimate`** (graph node
`lem:stationary-H3-estimate#second-derivatives`, `eq:u-H2-eps`, l.3020–3023, proof l.3035–3062):
for `n ≥ 2` there is `C_b ≥ 0`, depending only on `n` and `b`, such that for every `0 < ε ≤ 1` the
normalized smooth solution `u` of `eq:stationary-approx` satisfies `ε ‖Δₓu‖²_{L²} ≤ C_b` and
`ε ‖D²ₓu‖²_{L²} ≤ C_b`, with the Frobenius norm `|D²ₓu|² = Σᵢⱼ (∂ᵢ∂ⱼu)²`. -/
theorem exists_mul_integral_sum_sq_second_partials_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        ε * ∫ x, (Δ u x) ^ 2 ∂torusVolume ≤ C ∧
          ε * ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_mul_integral_sq_laplacian_le hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε hε1 u hu => ⟨h ε hε hε1 u hu, ?_⟩⟩
  rw [integral_sum_sq_second_partials_eq_integral_sq_laplacian hu.1 hu.2.1]
  exact h ε hε hε1 u hu

/-! ### Step 2: the third derivatives -/

/-- The energy inequality of Step 2: if `b·∇w = εΔw + εP − Q` at every point, then
`ε² ∫ (Δw)² ≤ 2ε ∫ b·∇w Δw + 2ε² ∫ P² + 2 ∫ Q²`, by Young's inequalities
`−ε²PΔw ≤ ε²P² + (ε²/4)(Δw)²` and `εQΔw ≤ Q² + (ε²/4)(Δw)²`. -/
private theorem sq_mul_integral_sq_laplacian_le_of_eq {b : Vec n → Vec n} (hb : Continuous b)
    {w P Q : Vec n → ℝ} (hw : ContDiff ℝ 2 w) (hP : Continuous P) (hQ : Continuous Q) {ε : ℝ}
    (heq : ∀ x, ⟪b x, ∇ w x⟫ = ε * Δ w x + ε * P x - Q x) :
    ε ^ 2 * ∫ x, Δ w x ^ 2 ∂torusVolume ≤
      2 * ε * ∫ x, ⟪b x, ∇ w x⟫ * Δ w x ∂torusVolume + 2 * ε ^ 2 * ∫ x, P x ^ 2 ∂torusVolume +
        2 * ∫ x, Q x ^ 2 ∂torusVolume := by
  have hΔ : Continuous (Δ w) := continuous_laplacian_of_contDiff_two hw
  have ht : Continuous fun x => ⟪b x, ∇ w x⟫ * Δ w x :=
    (hb.inner (continuous_gradient (hw.of_le (by norm_num)))).fun_mul hΔ
  have hpt : ∀ x, ε ^ 2 * Δ w x ^ 2 ≤
      2 * ε * (⟪b x, ∇ w x⟫ * Δ w x) + 2 * ε ^ 2 * P x ^ 2 + 2 * Q x ^ 2 := fun x => by
    linear_combination (-2 * ε * Δ w x) * heq x +
      (1 / 2 : ℝ) * sq_nonneg (ε * Δ w x + 2 * ε * P x) +
      (1 / 2 : ℝ) * sq_nonneg (ε * Δ w x - 2 * Q x)
  have h₁ : Continuous fun x => ε ^ 2 * Δ w x ^ 2 := continuous_const.fun_mul (hΔ.fun_pow 2)
  have h₂ : Continuous fun x => 2 * ε * (⟪b x, ∇ w x⟫ * Δ w x) := continuous_const.fun_mul ht
  have h₃ : Continuous fun x => 2 * ε ^ 2 * P x ^ 2 := continuous_const.fun_mul (hP.fun_pow 2)
  have h₄ : Continuous fun x => 2 * Q x ^ 2 := continuous_const.fun_mul (hQ.fun_pow 2)
  calc ε ^ 2 * ∫ x, Δ w x ^ 2 ∂torusVolume = ∫ x, ε ^ 2 * Δ w x ^ 2 ∂torusVolume :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x, (2 * ε * (⟪b x, ∇ w x⟫ * Δ w x) + 2 * ε ^ 2 * P x ^ 2 + 2 * Q x ^ 2)
          ∂torusVolume :=
        integral_mono (integrable_torusVolume_of_continuous h₁)
          (integrable_torusVolume_of_continuous ((h₂.fun_add h₃).fun_add h₄)) hpt
    _ = _ := by
        rw [integral_add (integrable_torusVolume_of_continuous (h₂.fun_add h₃))
            (integrable_torusVolume_of_continuous h₄),
          integral_add (integrable_torusVolume_of_continuous h₂)
            (integrable_torusVolume_of_continuous h₃),
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- `ε² ‖Δₓ∂ₖu‖²_{L²} ≤ C` for every `k` (Step 2, l.3064–3231, multiplied by `ε`). -/
private theorem exists_sq_mul_integral_sq_laplacian_fderiv_single_le (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u → ∀ k : Fin n,
        ε ^ 2 * ∫ x, (Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x) ^ 2
          ∂torusVolume ≤ C := by
  obtain ⟨K, hK, hdrift⟩ := exists_integral_inner_gradient_mul_laplacian_le_mul hb hb_per hb_div
  obtain ⟨CS, hCS, hS⟩ := exists_mul_integral_sum_sq_second_partials_le hn hb hb_per hb_div
  obtain ⟨CP, hCP, hpt⟩ := exists_partial_divergence_smul_acceleration_sq_le hb hb_per
  obtain ⟨CB, hCB, hbds⟩ :=
    exists_integral_norm_gradient_sq_le_and_integral_sq_le hn hb hb_per hb_div
  obtain ⟨Mb, hMb⟩ :=
    (isPeriodic_fderiv hb_per).exists_norm_le (hb.continuous_fderiv (by simp))
  refine ⟨2 * K * CS + 2 * CP * (CS + CB + CB) + 2 * Mb ^ 2 * CB, by positivity,
    fun ε hε hε1 u hu k => ?_⟩
  obtain ⟨hG, hU⟩ := hbds ε hε u hu
  have hF := (hS ε hε hε1 u hu).2
  have hus : ContDiff ℝ ∞ u := hu.1
  have hu1 : ContDiff ℝ 1 u := contDiff_infty.1 hus 1
  have hu2 : ContDiff ℝ 2 u := contDiff_infty.1 hus 2
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hus).2).2.continuous
  have huk : ContDiff ℝ ∞ fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1) :=
    (contDiff_infty_iff_fderiv.1 hus).2.clm_apply contDiff_const
  have huk_per : IsPeriodic fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1) :=
    fun z y => by simp only [isPeriodic_fderiv hu.2.1 z y]
  have hdiv : ContDiff ℝ ∞ fun x' => divergence (fun x'' => u x'' • acceleration b x'') x' :=
    contDiff_divergence_of_contDiff (hus.smul (contDiff_acceleration hb))
  -- the continuous integrands
  have hP : Continuous fun x => fderiv ℝ
      (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
        (EuclideanSpace.single k 1) :=
    (hdiv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQ : Continuous fun x => ⟪fderiv ℝ b x (EuclideanSpace.single k 1), ∇ u x⟫ :=
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).inner
      (continuous_gradient hu1)
  have hFc : Continuous fun x => ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hD2.clm_apply continuous_const).clm_apply continuous_const).fun_pow 2
  have hgc : Continuous fun x => ‖∇ u x‖ ^ 2 := (continuous_gradient hu1).norm.fun_pow 2
  -- the tested differentiated equation (l.3065–3096) with Young's inequalities
  have hE := sq_mul_integral_sq_laplacian_le_of_eq hb.continuous (contDiff_infty.1 huk 2) hP hQ
    (hu.inner_gradient_partial_eq hb hb_div k)
  -- the drift cancellation with `w = ∂ₖu` and `|∇ₓ∂ₖu|² ≤ |D²ₓu|²` (l.3098–3140)
  have hD := hdrift _ huk huk_per
  have hGk : ∫ x, ‖∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x‖ ^ 2
      ∂torusVolume ≤ ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume :=
    integral_mono (integrable_torusVolume_of_continuous
        ((continuous_gradient (contDiff_infty.1 huk 1)).norm.fun_pow 2))
      (integrable_torusVolume_of_continuous hFc) fun x => norm_gradient_fderiv_single_sq_le hu2 x k
  -- `‖∂ₖ∇ₓ·(cu)‖²_{L²} ≤ C (‖D²ₓu‖² + ‖∇ₓu‖² + ‖u‖²)` (l.3157–3189)
  have hPP := integral_le_mul_integral_add_add (hP.fun_pow 2) hFc hgc (hus.continuous.fun_pow 2)
    fun x => hpt u hu2 k x
  -- `‖(∂ₖb)·∇ₓu‖²_{L²} ≤ |D b|²_∞ ‖∇ₓu‖²` (l.3142–3156)
  have hQQ : ∫ x, ⟪fderiv ℝ b x (EuclideanSpace.single k 1), ∇ u x⟫ ^ 2 ∂torusVolume ≤
      Mb ^ 2 * ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_torusVolume_of_continuous (hQ.fun_pow 2))
      (integrable_torusVolume_of_continuous (continuous_const.fun_mul hgc)) fun x =>
        inner_sq_le_sq_mul_norm_sq ((norm_apply_single_le_norm _ k).trans (hMb x)) _
  -- collect the bounds, with `ε ≤ 1`
  have hG0 : 0 ≤ ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  have hU0 : 0 ≤ ∫ x, u x ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  have h₁ := (mul_le_mul_of_nonneg_left hGk hε.le).trans hF
  have h₂ := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * ε)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hK
  have h₄ := mul_le_mul_of_nonneg_left hF hε.le
  have h₅ := mul_le_of_le_one_left hCS hε1
  have h₆ := mul_le_of_le_one_left (add_nonneg hG0 hU0) (pow_le_one₀ hε.le hε1 (n := 2))
  have h₇ := mul_le_mul_of_nonneg_left hPP (sq_nonneg ε)
  have h₈ : CP * (ε ^ 2 * ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume +
        ε ^ 2 * (∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume + ∫ x, u x ^ 2 ∂torusVolume)) ≤
      CP * (CS + CB + CB) :=
    mul_le_mul_of_nonneg_left (by linarith) hCP
  have h₉ := mul_le_mul_of_nonneg_left hG (sq_nonneg Mb)
  linarith

/-- **Step 2 of the proof of `lem:stationary-H3-estimate`** (graph node
`lem:stationary-H3-estimate#third-derivatives`, `eq:stationary-H3-estimate`, l.3025–3030, proof
l.3064–3240): for `n ≥ 2` there is `C_b ≥ 0`, depending only on `n` and `b`, such that for every
`0 < ε ≤ 1` the normalized smooth solution `u` of `eq:stationary-approx` satisfies
`ε ‖Δₓ∂ₖu‖²_{L²} ≤ C_b ε⁻¹` for every `k` and `‖D³ₓu‖²_{L²} ≤ C_b ε⁻²`, with the Frobenius norm
`|D³ₓu|² = Σᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)²`. -/
theorem exists_integral_sum_sq_third_partials_le_div_sq (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        (∀ k : Fin n, ε * ∫ x, (Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single k 1)) x) ^ 2
            ∂torusVolume ≤ C / ε) ∧
          ∫ x, ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ^ 2 ∂torusVolume ≤
            C / ε ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_sq_mul_integral_sq_laplacian_fderiv_single_le hn hb hb_per hb_div
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨(n + 1) * C, mul_nonneg (by linarith) hC, fun ε hε hε1 u hu => ⟨fun k => ?_, ?_⟩⟩
  · have hk := h ε hε hε1 u hu k
    have hC' : C ≤ (n + 1) * C := le_mul_of_one_le_left hC (by linarith)
    rw [le_div_iff₀ hε]
    linarith
  · rw [integral_sum_sq_third_partials_eq_sum_integral_sq_laplacian hu.1 hu.2.1,
      le_div_iff₀ (pow_pos hε 2), Finset.sum_mul]
    calc ∑ k, (∫ x, (Δ (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) x) ^ 2
          ∂torusVolume) * ε ^ 2
        ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by linarith [h ε hε hε1 u hu k]
      _ = n * C := by simp
      _ ≤ (n + 1) * C := by linarith

/-! ### The lemma -/

/-- **`lem:stationary-H3-estimate`** (l.3016–3031, proof l.3033–3241): for `n ≥ 2` there is
`C_b ≥ 0`, depending only on `n` and `b`, such that for every `0 < ε ≤ 1` the normalized smooth
solution `u` of `eq:stationary-approx` satisfies `ε ‖D²ₓu‖²_{L²} ≤ C_b` (`eq:u-H2-eps`) and
`‖D³ₓu‖²_{L²} ≤ C_b ε⁻²` (`eq:stationary-H3-estimate`, squared), with Frobenius norms. -/
theorem exists_stationary_h3_estimate (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        ε * ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume ≤ C ∧
          ∫ x, ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ^ 2 ∂torusVolume ≤
            C / ε ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mul_integral_sum_sq_second_partials_le hn hb hb_per hb_div
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_sum_sq_third_partials_le_div_sq hn hb hb_per hb_div
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε hε1 u hu => ⟨?_, ?_⟩⟩
  · linarith [(h₁ ε hε hε1 u hu).2]
  · calc _ ≤ C₂ / ε ^ 2 := (h₂ ε hε hε1 u hu).2
      _ ≤ (C₁ + C₂) / ε ^ 2 := by gcongr; linarith

end StationaryKFP
