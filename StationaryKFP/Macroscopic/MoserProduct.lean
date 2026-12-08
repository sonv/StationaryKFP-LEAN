/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence of the Moser product

The Moser iterations of Steps 3 and 5 of the proof of Theorem `thm:stationary-bounds` multiply the
one-step constants `(C_b (p_k + 1))^{1/p_k}` along geometric exponents `p_k = μ^k p_*`, with
`μ > 1`. The product converges because `∑ₖ p_k⁻¹ < ∞` and `∑ₖ p_k⁻¹ log (p_k + 1) < ∞`.

This file formalizes the graph node `thm:stationary-bounds#moser-product`:
`main-ndim-projection.tex`, l. 1826–1833 (Step 3, the positive iteration with `p_k = μ^{k+1}`,
that is, `p_* = μ`) and l. 1954–1958 (Step 5, the negative iteration with `p_k = μ^k p_0`, whose
product "converges as in the positive iteration", l. 1956).

## Main statement

* `StationaryKFP.moser_product`: for `μ > 1`, `p₀ > 0` and `C > 0`, the series `∑ₖ (μ^k p₀)⁻¹` and
  `∑ₖ (μ^k p₀)⁻¹ log (μ^k p₀ + 1)` converge, and the partial products
  `∏_{k < N} (C (μ^k p₀ + 1))^{(μ^k p₀)⁻¹}` converge to a finite limit.
-/

public section

open Filter Topology

namespace StationaryKFP

variable {n : ℕ}

/-- The geometric exponents `μ^k p₀` are positive. -/
private lemma moserExponent_pos {μ p₀ : ℝ} (hμ : 1 < μ) (hp₀ : 0 < p₀) (k : ℕ) :
    0 < μ ^ k * p₀ :=
  mul_pos (pow_pos (zero_lt_one.trans hμ) k) hp₀

/-- The reciprocal of a geometric exponent is a geometric sequence:
`(μ^k p₀)⁻¹ = (μ⁻¹)^k p₀⁻¹`. -/
private lemma moserExponent_inv (μ p₀ : ℝ) (k : ℕ) : (μ ^ k * p₀)⁻¹ = μ⁻¹ ^ k * p₀⁻¹ := by
  rw [mul_inv, inv_pow]

/-- `log (μ^k p₀ + 1) ≤ k log μ + log (p₀ + 1)`, since `μ^k p₀ + 1 ≤ μ^k (p₀ + 1)`. -/
private lemma log_moserExponent_add_one_le {μ p₀ : ℝ} (hμ : 1 < μ) (hp₀ : 0 < p₀) (k : ℕ) :
    Real.log (μ ^ k * p₀ + 1) ≤ k * Real.log μ + Real.log (p₀ + 1) := by
  have hμ₀ : 0 < μ := zero_lt_one.trans hμ
  have hμk : 1 ≤ μ ^ k := one_le_pow₀ hμ.le
  have hpos := moserExponent_pos hμ hp₀ k
  calc Real.log (μ ^ k * p₀ + 1) ≤ Real.log (μ ^ k * (p₀ + 1)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = k * Real.log μ + Real.log (p₀ + 1) := by
        rw [Real.log_mul (pow_pos hμ₀ k).ne' (by linarith), Real.log_pow]

/-- **Convergence of the Moser product** (graph node `thm:stationary-bounds#moser-product`,
`main-ndim-projection.tex`, l. 1826–1833 and l. 1954–1958). For `μ > 1`, `p₀ > 0` and `C > 0`, along
the geometric exponents `p_k = μ^k p₀` the series `∑ₖ p_k⁻¹` and `∑ₖ p_k⁻¹ log (p_k + 1)` converge,
and the partial products of `∏ₖ (C (p_k + 1))^{1/p_k}` converge to a finite limit. The positive
iteration of Step 3 is the case `p₀ = μ` (`p_k = μ^{k+1}`), and the negative iteration of Step 5 the
case of the small seed exponent `p₀`. -/
theorem moser_product {μ p₀ C : ℝ} (hμ : 1 < μ) (hp₀ : 0 < p₀) (hC : 0 < C) :
    Summable (fun k : ℕ => (μ ^ k * p₀)⁻¹) ∧
      Summable (fun k : ℕ => (μ ^ k * p₀)⁻¹ * Real.log (μ ^ k * p₀ + 1)) ∧
      ∃ P : ℝ, Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N,
        (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹) atTop (𝓝 P) := by
  have hr₀ : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.le)
  have hr₁ : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hgeom : Summable fun k : ℕ => μ⁻¹ ^ k := summable_geometric_of_lt_one hr₀ hr₁
  -- The series `∑ₖ (μ^k p₀)⁻¹` is geometric.
  have h₁ : Summable fun k : ℕ => (μ ^ k * p₀)⁻¹ := by
    simpa only [moserExponent_inv] using hgeom.mul_right p₀⁻¹
  -- The series `∑ₖ (μ^k p₀)⁻¹ log (μ^k p₀ + 1)` is dominated by `∑ₖ (μ⁻¹)^k p₀⁻¹ (k log μ + c)`.
  have h₂ : Summable fun k : ℕ => (μ ^ k * p₀)⁻¹ * Real.log (μ ^ k * p₀ + 1) := by
    have hnorm : ‖μ⁻¹‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
    have hdom : Summable fun k : ℕ =>
        μ⁻¹ ^ k * p₀⁻¹ * (k * Real.log μ + Real.log (p₀ + 1)) := by
      have hA := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left
        (p₀⁻¹ * Real.log μ)
      have hB := hgeom.mul_left (p₀⁻¹ * Real.log (p₀ + 1))
      convert hA.add hB using 1
      funext k
      ring
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
    · have hpos := moserExponent_pos hμ hp₀ k
      exact mul_nonneg (inv_nonneg.2 hpos.le) (Real.log_nonneg (by linarith))
    · have hpos := moserExponent_pos hμ hp₀ k
      rw [← moserExponent_inv]
      exact mul_le_mul_of_nonneg_left (log_moserExponent_add_one_le hμ hp₀ k)
        (inv_nonneg.2 hpos.le)
  refine ⟨h₁, h₂, ?_⟩
  -- Each factor is `exp aₖ` with `aₖ = (μ^k p₀)⁻¹ (log C + log (μ^k p₀ + 1))`, and `∑ₖ aₖ < ∞`.
  have hsum : Summable fun k : ℕ =>
      Real.log C * (μ ^ k * p₀)⁻¹ + (μ ^ k * p₀)⁻¹ * Real.log (μ ^ k * p₀ + 1) :=
    (h₁.mul_left (Real.log C)).add h₂
  have hprod : ∀ N : ℕ, Real.exp (∑ k ∈ Finset.range N,
      (Real.log C * (μ ^ k * p₀)⁻¹ + (μ ^ k * p₀)⁻¹ * Real.log (μ ^ k * p₀ + 1))) =
      ∏ k ∈ Finset.range N, (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹ := by
    intro N
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hpos := moserExponent_pos hμ hp₀ k
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hC.ne' (by positivity)]
    congr 1
    ring
  exact ⟨_, ((Real.continuous_exp.tendsto _).comp hsum.tendsto_sum_tsum_nat).congr hprod⟩

end StationaryKFP
