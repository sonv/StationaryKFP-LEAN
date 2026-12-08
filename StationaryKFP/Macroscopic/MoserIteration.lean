/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.MoserProduct
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Moser iteration

The iteration of Steps 3 and 5 of the proof of `thm:stationary-bounds` (`main-ndim-projection.tex`,
commit `1f1676f`, l.1826–1838 and l.1954–1959), once for both signs ("the product of the constants
converges as in the positive iteration", l.1956), together with the passage from the `L^{p_k}`
bounds to the `L^∞` bound at its end (l.1834–1838 and l.1959). This module has no graph node of
its own: it is the iteration inside the graph nodes
`thm:stationary-bounds#positive-moser` and `thm:stationary-bounds#negative-moser`, and it consumes
the product of the node `thm:stationary-bounds#moser-product` (`moser_product`).
Norms are `‖g‖_{Lᵖ} = eLpNorm g (ENNReal.ofReal p) torusVolume` in `ℝ≥0∞`.

* `abs_le_of_forall_eLpNorm_le`: if a continuous periodic `g` satisfies `‖g‖_{L^{p_k}} ≤ K` along
  exponents `p_k → ∞`, then `|g| ≤ K` everywhere. This is the limit `‖g‖_{L^{p_k}} → ‖g‖_{L^∞}` on
  the probability space `𝕋ⁿ` (l.1834), which the graph treats as routine measure theory.
* `exists_abs_le_of_moser_iteration`: for `μ > 1`, `p₀ > 0` and `C ≥ 1` there is a finite `P ≥ 1`,
  depending only on `μ`, `p₀` and `C`, such that every continuous periodic `g` with the one-step
  gains `‖g‖_{L^{μ p_k}} ≤ (C (p_k + 1))^{1/p_k} ‖g‖_{L^{p_k}}` along `p_k = μᵏ p₀` and the seed
  `‖g‖_{L^{p₀}} ≤ K` satisfies `|g| ≤ P K` everywhere.

For the first statement, suppose `|g x₀| > K' > K`. The superlevel set `B = {|g| > K'}` is open,
nonempty and periodic, so it has positive measure in the cell: otherwise `|g| ≤ K'` almost
everywhere on `𝕋ⁿ`, hence almost everywhere on `ℝⁿ` by periodicity (`ae_of_ae_torusVolume`), which
the open nonempty set `B` forbids. Chebyshev's inequality (`mul_meas_ge_le_pow_eLpNorm'`) gives
`K'^q |B| ≤ ‖g‖^q_{L^q} ≤ K^q`, so `|B| ≤ (K/K')^q`, which tends to `0` as `q = p_k → ∞`: a
contradiction. For the second, every factor `(C (p_k + 1))^{1/p_k}` is at least `1` because
`C ≥ 1`, so the partial products increase to the limit `P` given by `moser_product` and are bounded
by it (`Monotone.ge_of_tendsto`). By induction on `N`,
`‖g‖_{L^{p_N}} ≤ (∏_{k<N} (C (p_k + 1))^{1/p_k}) K ≤ P K`, and the first statement applies because
`p_N = μᴺ p₀ → ∞`.

Both statements concern an arbitrary continuous periodic function `g`, not the solution of
`eq:stationary-approx`; Steps 3 and 5 apply them to `g = u` and `g = u⁻¹`. Nothing here assumes the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the existence or
uniqueness of the solution.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace StationaryKFP

variable {n : ℕ}

/-- A superlevel set `{|g| > c}` of a continuous periodic function that contains a point has
positive measure in the cell: otherwise `|g| ≤ c` almost everywhere on `𝕋ⁿ`, hence on `ℝⁿ` by
periodicity, which the open nonempty set `{|g| > c}` forbids. -/
private theorem torusVolume_setOf_lt_abs_pos {g : Vec n → ℝ} (hg : Continuous g)
    (hg_per : IsPeriodic g) {c : ℝ} {x : Vec n} (hx : c < |g x|) :
    0 < torusVolume {y | c < |g y|} := by
  have hvol : 0 < volume {y : Vec n | c < |g y|} :=
    (isOpen_lt continuous_const hg.abs).measure_pos volume ⟨x, hx⟩
  refine pos_iff_ne_zero.2 fun h0 => hvol.ne' ?_
  have hae : ∀ᵐ y ∂torusVolume, |g y| ≤ c := by
    rw [ae_iff]
    simpa only [not_le] using h0
  have hae' : ∀ᵐ y, |g y| ≤ c :=
    ae_of_ae_torusVolume (P := fun y => |g y| ≤ c) (fun z y => by simp only [hg_per z y]) hae
  rw [ae_iff] at hae'
  simpa only [not_le] using hae'

/-- **From `Lᵖ` bounds to a pointwise bound** (the limit `‖g‖_{L^{p_k}} → ‖g‖_{L^∞}` used at the
end of Steps 3 and 5 of the proof of `thm:stationary-bounds`, l.1834–1838 and l.1959, inside the
graph nodes `thm:stationary-bounds#positive-moser` and `thm:stationary-bounds#negative-moser`,
which treat it as routine measure theory): if a continuous periodic function `g` satisfies
`‖g‖_{L^{p_k}(𝕋ⁿ)} ≤ K` along exponents `p_k → ∞`, then `|g x| ≤ K` at every point. -/
theorem abs_le_of_forall_eLpNorm_le {g : Vec n → ℝ} (hg : Continuous g) (hg_per : IsPeriodic g)
    {K : ℝ} (hK : 0 ≤ K) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (h : ∀ k, eLpNorm g (ENNReal.ofReal (p k)) torusVolume ≤ ENNReal.ofReal K) (x : Vec n) :
    |g x| ≤ K := by
  by_contra hlt
  obtain ⟨K', hKK', hK'x⟩ := exists_between (not_le.1 hlt)
  have hK' : 0 < K' := hK.trans_lt hKK'
  have hB : 0 < torusVolume {y | K' < |g y|} := torusVolume_setOf_lt_abs_pos hg hg_per hK'x
  -- Chebyshev's inequality at every positive exponent: `K'^q |B| ≤ ‖g‖^q_{L^q} ≤ K^q`.
  have hcheb : ∀ k, 0 < p k →
      ENNReal.ofReal K' ^ p k * torusVolume {y | K' < |g y|} ≤ ENNReal.ofReal K ^ p k := by
    intro k hk
    have h1 := mul_meas_ge_le_pow_eLpNorm' (torusVolume : Measure (Vec n))
      (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top (f := g) (ENNReal.ofReal K')
    rw [ENNReal.toReal_ofReal hk.le] at h1
    have hsub : {y | K' < |g y|} ⊆ {y | ENNReal.ofReal K' ≤ ‖g y‖ₑ} := fun y hy => by
      show ENNReal.ofReal K' ≤ ‖g y‖ₑ
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hy)
    calc ENNReal.ofReal K' ^ p k * torusVolume {y | K' < |g y|}
        ≤ ENNReal.ofReal K' ^ p k * torusVolume {y | ENNReal.ofReal K' ≤ ‖g y‖ₑ} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ eLpNorm g (ENNReal.ofReal (p k)) torusVolume ^ p k := h1
      _ ≤ ENNReal.ofReal K ^ p k := ENNReal.rpow_le_rpow (h k) hk.le
  -- Hence `|B| ≤ (K/K')^q`, and `(K/K')^q → 0` as `q = p_k → ∞`.
  have hr : ENNReal.ofReal K / ENNReal.ofReal K' < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hK').ne') (Or.inl ENNReal.ofReal_ne_top),
      one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff hK').2 hKK'
  have hle : torusVolume {y | K' < |g y|} ≤ 0 := by
    refine ge_of_tendsto ((ENNReal.tendsto_rpow_atTop_of_base_lt_one hr).comp hp) ?_
    filter_upwards [hp.eventually_gt_atTop 0] with k hk
    show torusVolume {y | K' < |g y|} ≤ (ENNReal.ofReal K / ENNReal.ofReal K') ^ p k
    have hne : ENNReal.ofReal K' ^ p k ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hK') ENNReal.ofReal_ne_top).ne'
    have hne' : ENNReal.ofReal K' ^ p k ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hk.le ENNReal.ofReal_ne_top
    rw [ENNReal.div_rpow_of_nonneg _ _ hk.le, ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl hne')]
    exact (mul_comm _ _).trans_le (hcheb k hk)
  exact hB.ne' (nonpos_iff_eq_zero.1 hle)

/-- **The Moser iteration** (Steps 3 and 5 of the proof of `thm:stationary-bounds`, l.1826–1838 and
l.1954–1959, the iteration inside the graph nodes `thm:stationary-bounds#positive-moser` and
`thm:stationary-bounds#negative-moser`, with the product of graph node
`thm:stationary-bounds#moser-product`): for `μ > 1`, `p₀ > 0` and `C ≥ 1` there is a finite
`P ≥ 1` such that every continuous periodic `g` with the one-step gains
`‖g‖_{L^{μ p_k}} ≤ (C (p_k + 1))^{1/p_k} ‖g‖_{L^{p_k}}` along `p_k = μᵏ p₀` and the seed
`‖g‖_{L^{p₀}} ≤ K` satisfies `|g x| ≤ P K` at every point. -/
theorem exists_abs_le_of_moser_iteration {μ p₀ C : ℝ} (hμ : 1 < μ) (hp₀ : 0 < p₀) (hC : 1 ≤ C) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ g : Vec n → ℝ, Continuous g → IsPeriodic g →
      (∀ k : ℕ, eLpNorm g (ENNReal.ofReal (μ ^ k * p₀ * μ)) torusVolume ≤
        ENNReal.ofReal ((C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹) *
          eLpNorm g (ENNReal.ofReal (μ ^ k * p₀)) torusVolume) →
      ∀ K : ℝ, 0 ≤ K → eLpNorm g (ENNReal.ofReal p₀) torusVolume ≤ ENNReal.ofReal K →
        ∀ x, |g x| ≤ P * K := by
  obtain ⟨-, -, P, hP⟩ := moser_product hμ hp₀ (zero_lt_one.trans_le hC)
  -- Every factor `aₖ = (C (μᵏ p₀ + 1))^{(μᵏ p₀)⁻¹}` is at least `1`.
  have hpos : ∀ k : ℕ, 0 < μ ^ k * p₀ := fun k =>
    mul_pos (pow_pos (zero_lt_one.trans hμ) k) hp₀
  have ha : ∀ k : ℕ, 1 ≤ (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹ := fun k =>
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hC (by linarith [hpos k]))
      (inv_nonneg.2 (hpos k).le)
  -- So the partial products increase to `P` and are bounded by it.
  have hmono : Monotone fun N : ℕ => ∏ k ∈ Finset.range N,
      (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹ := by
    refine monotone_nat_of_le_succ fun N => ?_
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun k _ => zero_le_one.trans (ha k)) (ha N)
  have hle : ∀ N : ℕ, ∏ k ∈ Finset.range N, (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹ ≤ P :=
    hmono.ge_of_tendsto hP
  have hP1 : 1 ≤ P := by
    simpa only [Finset.range_zero, Finset.prod_empty] using hle 0
  refine ⟨P, hP1, fun g hg hg_per hstep K hK hseed x => ?_⟩
  -- By induction, `‖g‖_{L^{p_N}} ≤ (∏_{k<N} aₖ) K`.
  have hiter : ∀ N : ℕ, eLpNorm g (ENNReal.ofReal (μ ^ N * p₀)) torusVolume ≤
      ENNReal.ofReal ((∏ k ∈ Finset.range N, (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹) * K) := by
    intro N
    induction N with
    | zero => simpa only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty] using hseed
    | succ N ih =>
      rw [show μ ^ (N + 1) * p₀ = μ ^ N * p₀ * μ by ring, Finset.prod_range_succ]
      calc eLpNorm g (ENNReal.ofReal (μ ^ N * p₀ * μ)) torusVolume
          ≤ ENNReal.ofReal ((C * (μ ^ N * p₀ + 1)) ^ (μ ^ N * p₀)⁻¹) *
              eLpNorm g (ENNReal.ofReal (μ ^ N * p₀)) torusVolume := hstep N
        _ ≤ ENNReal.ofReal ((C * (μ ^ N * p₀ + 1)) ^ (μ ^ N * p₀)⁻¹) *
              ENNReal.ofReal
                ((∏ k ∈ Finset.range N, (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹) * K) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal ((∏ k ∈ Finset.range N, (C * (μ ^ k * p₀ + 1)) ^ (μ ^ k * p₀)⁻¹) *
              (C * (μ ^ N * p₀ + 1)) ^ (μ ^ N * p₀)⁻¹ * K) := by
            rw [← ENNReal.ofReal_mul (zero_le_one.trans (ha N))]
            congr 1
            ring
  -- The exponents `p_N = μᴺ p₀` tend to infinity, and `(∏_{k<N} aₖ) K ≤ P K`.
  have hlim : Tendsto (fun N : ℕ => μ ^ N * p₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const hp₀
  exact abs_le_of_forall_eLpNorm_le hg hg_per (mul_nonneg (zero_le_one.trans hP1) hK) hlim
    (fun N => (hiter N).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hle N) hK)))
    x

end StationaryKFP
