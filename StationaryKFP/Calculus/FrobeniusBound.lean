/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs

/-!
# Operator norms and Frobenius norms of second and third derivatives

The source `main-ndim-projection.tex` (commit `1f1676f`) measures matrices by Frobenius norms
(l.450), and the project uses the same convention for tensors: `|D²u(x)|² = ∑ᵢⱼ (∂ᵢ∂ⱼu(x))²` and
`|D³u(x)|² = ∑ᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu(x))²`, written with iterated `fderiv` at the coordinate vectors
`eᵢ = EuclideanSpace.single i 1`. The residual bounds `lem:stationary-residual-bound#by-H2` and
`lem:stationary-residual-gradient-bound#by-H3` (`Approximation/ResidualBound` and
`Approximation/ResidualGradientBound`) use the operator norm `‖iteratedFDeriv ℝ k a x‖` instead.
This file proves that the operator norm is at most the Frobenius norm:

* `norm_iteratedFDeriv_two_sq_le_sum_sq_second_partials`: `‖D²u(x)‖² ≤ ∑ᵢⱼ (∂ᵢ∂ⱼu(x))²`;
* `norm_iteratedFDeriv_three_sq_le_sum_sq_third_partials`: `‖D³u(x)‖² ≤ ∑ᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu(x))²`.

These bounds have no graph node of their own. They bridge the two norms for the users of those
residual bounds: in the source, `|D²ₓu(x)|` in `eq:gx-stationary-pointwise` and
`eq:Tg-stationary-pointwise` (l.3294–3302, l.3314–3322) and `|D³ₓu(x)|` in `eq:grad-Tg-pointwise`
(l.3418–3432) are Frobenius norms. `Approximation/StationaryResidualBounds` uses them to combine
those residual bounds with the Frobenius bounds of `lem:stationary-H3-estimate` and
`lem:stationary-residual-bound#u-H2`, in `lem:stationary-residual-bound` (l.3265–3382) and
`lem:stationary-residual-gradient-bound` (l.3384–3449).

The proof expands every argument of a real multilinear form `T` on `ℝⁿ` in the coordinate basis,
`T(v₁, …, v_k) = ∑ v₁(i₁) ⋯ v_k(i_k) T(e_{i₁}, …, e_{i_k})`, and applies the Cauchy–Schwarz
inequality for finite sums. Since `∑ ∏ⱼ vⱼ(iⱼ)² = ∏ⱼ ‖vⱼ‖²`, this gives `|T v| ≤ F ∏ⱼ ‖vⱼ‖` with
`F` the Frobenius norm of `T`, so `‖T‖ ≤ F`. For every function `u`, the entries of
`iteratedFDeriv ℝ k u x` are the iterated `fderiv`s, the outermost derivative taking the first
vector (`iteratedFDeriv_two_apply`, and `iteratedFDeriv_succ_apply_right` for `k = 3`). So both
bounds hold for every `u`, and their smoothness hypotheses are not used.
-/

public section

namespace StationaryKFP

variable {n : ℕ}

/-- The operator norm of a real `k`-linear form `T` on `ℝⁿ` is at most its Frobenius norm:
`‖T‖² ≤ ∑_r T(e_{r 0}, …, e_{r (k-1)})²`, the sum over all `r : Fin k → Fin n`. -/
private theorem norm_sq_le_sum_sq_apply_single {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec n) ℝ) :
    ‖T‖ ^ 2 ≤ ∑ r : Fin k → Fin n, T (fun j => EuclideanSpace.single (r j) 1) ^ 2 := by
  have hS : 0 ≤ ∑ r : Fin k → Fin n, T (fun j => EuclideanSpace.single (r j) 1) ^ 2 :=
    Finset.sum_nonneg fun r _ => sq_nonneg _
  suffices h : ‖T‖ ≤ √(∑ r : Fin k → Fin n, T (fun j => EuclideanSpace.single (r j) 1) ^ 2) by
    calc ‖T‖ ^ 2 ≤ √(∑ r : Fin k → Fin n, T (fun j => EuclideanSpace.single (r j) 1) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg T) h 2
      _ = _ := Real.sq_sqrt hS
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun m => ?_
  -- Expand every argument in the coordinate basis.
  have hm : (fun j => ∑ i, m j i • EuclideanSpace.single i (1 : ℝ)) = m := by
    funext j
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (m j)
  have hT : T m = ∑ r : Fin k → Fin n,
      (∏ j, m j (r j)) * T (fun j => EuclideanSpace.single (r j) 1) := by
    conv_lhs => rw [← hm]
    rw [ContinuousMultilinearMap.map_sum]
    simp_rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  -- The squared coefficients sum to the product of the squared norms.
  have hnorm : ∑ r : Fin k → Fin n, (∏ j, m j (r j)) ^ 2 = (∏ j, ‖m j‖) ^ 2 := by
    rw [← Finset.prod_pow]
    simp_rw [EuclideanSpace.real_norm_sq_eq, Fintype.prod_sum, Finset.prod_pow]
  have hP : 0 ≤ ∏ j, ‖m j‖ := Finset.prod_nonneg fun j _ => norm_nonneg (m j)
  rw [Real.norm_eq_abs, hT]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hP)
  calc (∑ r : Fin k → Fin n, (∏ j, m j (r j)) * T (fun j => EuclideanSpace.single (r j) 1)) ^ 2
      ≤ (∑ r : Fin k → Fin n, (∏ j, m j (r j)) ^ 2) *
          ∑ r : Fin k → Fin n, T (fun j => EuclideanSpace.single (r j) 1) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (√(∑ r : Fin k → Fin n, T (fun j => EuclideanSpace.single (r j) 1) ^ 2) *
          ∏ j, ‖m j‖) ^ 2 := by
        rw [hnorm, mul_pow, Real.sq_sqrt hS, mul_comm]

/-- The third derivative as an iterated `fderiv`, for every function `u`:
`D³u(x)(m₀, m₁, m₂) = D(D(Du))(x) m₀ m₁ m₂`, the outermost derivative taking `m₀`. -/
private theorem iteratedFDeriv_three_apply_eq (u : Vec n → ℝ) (x : Vec n) (m : Fin 3 → Vec n) :
    iteratedFDeriv ℝ 3 u x m = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-- **The second derivative**: for a `C²` function `u` on `ℝⁿ`, the operator norm of `D²u(x)` is at
most its Frobenius norm, `‖D²u(x)‖² ≤ Σᵢⱼ (∂ᵢ∂ⱼu(x))²`. This has no graph node of its own: it
bridges the operator norm of `lem:stationary-residual-bound#by-H2` (`Approximation/ResidualBound`)
and the Frobenius norm (l.450) of `|D²ₓu(x)|` in `eq:gx-stationary-pointwise` and
`eq:Tg-stationary-pointwise` (l.3294–3302, l.3314–3322), for `lem:stationary-residual-bound`
(l.3265–3382). The bound holds for every function `u`; the hypothesis `C²` is not used. -/
theorem norm_iteratedFDeriv_two_sq_le_sum_sq_second_partials {u : Vec n → ℝ}
    (_hu : ContDiff ℝ 2 u) (x : Vec n) :
    ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ≤
      ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 := by
  refine (norm_sq_le_sum_sq_apply_single (iteratedFDeriv ℝ 2 u x)).trans_eq ?_
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

/-- **The third derivative**: for a `C³` function `u` on `ℝⁿ`, the operator norm of `D³u(x)` is at
most its Frobenius norm, `‖D³u(x)‖² ≤ Σᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu(x))²`. This has no graph node of its own: it
bridges the operator norm of `lem:stationary-residual-gradient-bound#by-H3`
(`Approximation/ResidualGradientBound`) and the Frobenius norm of `|D³ₓu(x)|` in
`eq:grad-Tg-pointwise` (l.3418–3432), for `lem:stationary-residual-gradient-bound` (l.3384–3449).
The bound holds for every function `u`; the hypothesis `C³` is not used. -/
theorem norm_iteratedFDeriv_three_sq_le_sum_sq_third_partials {u : Vec n → ℝ}
    (_hu : ContDiff ℝ 3 u) (x : Vec n) :
    ‖iteratedFDeriv ℝ 3 u x‖ ^ 2 ≤
      ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ^ 2 := by
  refine (norm_sq_le_sum_sq_apply_single (iteratedFDeriv ℝ 3 u x)).trans_eq ?_
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedFDeriv_three_apply_eq]
  rfl

end StationaryKFP
