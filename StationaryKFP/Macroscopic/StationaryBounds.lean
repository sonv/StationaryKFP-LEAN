/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.EntropySeed
import StationaryKFP.Macroscopic.InverseSeed
import StationaryKFP.Macroscopic.LogGradientBound
import StationaryKFP.Macroscopic.MoserIteration
import StationaryKFP.Macroscopic.MoserStep
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Torus.SobolevEmbedding
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform positivity and first derivatives of the stationary density

The theorem `thm:stationary-bounds` of `main-ndim-projection.tex` (commit `1f1676f`, l.1640–1659,
proof l.1661–1973) and the last steps of its proof. For `n ≥ 2`, smooth
periodic `b` with `∇ₓ·b = 0`, `ε > 0` and a normalized smooth solution `u` of
`eq:stationary-approx` (l.228–231), this module proves:
* `exists_forall_le_of_isCorrectedStationaryDensity`: the upper bound `u ≤ C_b` of `eq:u-upper`
  (graph node `thm:stationary-bounds#positive-moser`, Step 3, l.1781–1838);
* `exists_forall_le_and_ofReal_le_torusVolume_of_isCorrectedStationaryDensity`: the anchor set
  `eq:anchor-set` (graph node `thm:stationary-bounds#anchor-set`, Step 4, l.1840–1858): `u ≤ C_b`,
  and `E = {u ≥ 1/2}` has `|E| ≥ 1/(2C_b)`;
* `exists_eLpNorm_inv_le`: the inverse seed `eq:inverse-seed` (graph node
  `thm:stationary-bounds#inverse-seed`, Step 4, l.1895–1943): `‖u⁻¹‖_{L^{p₀}} ≤ C_b` for some
  `p₀ ∈ (0, 1]`;
* `exists_forall_inv_le_of_isCorrectedStationaryDensity`: the lower bound `u⁻¹ ≤ C_b` (graph node
  `thm:stationary-bounds#negative-moser`, Step 5, l.1945–1959);
* `exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity`: the gradient bound `eq:u-H1`
  (graph node `thm:stationary-bounds#gradient-bound`, l.1962–1972);
* `exists_stationary_bounds`: the theorem `thm:stationary-bounds`, that is constants
  `0 < c_b < C_b` with `c_b ≤ u ≤ C_b` (`eq:u-uniform-positive`), `‖∇ₓ log u‖_{L²} ≤ C_b`
  (`eq:log-u-H1`) and `‖∇ₓu‖_{L²} ≤ C_b` (`eq:u-H1`).
Each constant is chosen before `ε` and `u` and depends only on `n` and `b`. The norms are
`‖g‖_{Lᵖ} = eLpNorm g (ENNReal.ofReal p) torusVolume` in `ℝ≥0∞`, and the `L²` norm of a gradient
is the frozen `torusL2Norm`; the `L^∞` bounds are stated at every point, as
`eq:u-uniform-positive` states them. The source states the theorem for `0 < ε ≤ 1`; no step uses
`ε ≤ 1`.

The routes are the source's, and each step consumes proved results. Let `μ` be the Sobolev
exponent of `eq:mu-def`, so `μ > 1` (`one_lt_sobolevExponent`).
* Step 3 (l.1819–1838). The Moser iteration `exists_abs_le_of_moser_iteration` (with
  the product `moser_product` of graph node `thm:stationary-bounds#moser-product`)
  runs along `p_k = μ^{k+1}`, that is from `p₀ = μ`, for `g = u`. Its one-step gains are
  `exists_eLpNorm_mul_sobolevExponent_le` at `p = p_k > 1`, and its seed is
  `‖u‖_{L^μ} ≤ C` of `eq:u-seed` (`exists_eLpNorm_sobolevExponent_le`, graph node
  `thm:stationary-bounds#entropy-seed`). So `u ≤ |u| ≤ P C`.
* Step 4 (l.1840–1943). The anchor set `ofReal_one_div_two_mul_le_torusVolume_setOf` and the
  inverse seed `exists_eLpNorm_inv_le_of_forall_le` hold for any upper bound; they are
  applied to the bound of Step 3.
* Step 5 (l.1945–1959). The same iteration runs along `p_k = μᵏ p₀`, with the `p₀` of the
  inverse seed, for `g = u⁻¹`, which is continuous and periodic since `u > 0`. Its one-step gains
  are `exists_eLpNorm_inv_mul_sobolevExponent_le` and its seed is the inverse seed.
  So `u⁻¹ ≤ |u⁻¹| ≤ P K`.
* The gradient bound (l.1962–1972). At a point where `u > 0`, the chain rule `gradient_comp`
  gives `∇ₓ log u = u⁻¹ ∇ₓu`, so `|∇ₓu| = u |∇ₓ log u| ≤ C_b |∇ₓ log u|` by Step 3, and
  `‖∇ₓ log u‖_{L²}` is bounded by `eq:log-u-H1` (`exists_torusL2Norm_gradient_log_le`, graph node
  `thm:stationary-bounds#log-H1`). As the graph records, only the upper bound
  `u ≤ C_b` is used here.
* The theorem. Steps 3 and 5 give `eq:u-uniform-positive` (l.1959–1960), with `c_b` the
  reciprocal of the constant of Step 5. One constant `C_b`, larger than `c_b` and than the
  constants of Step 3, of `eq:log-u-H1` and of the gradient bound, serves for the three upper
  bounds, so `c_b < C_b`.

The smoothness, the periodicity and the normalization of the solution `u` are part of the frozen
solution class `IsCorrectedStationaryDensity` (`Defs`), and its positivity, which makes `u⁻¹`
continuous and periodic and `log u` differentiable, is the proved
`IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem,
the strong maximum principle, elliptic regularity, or the existence or uniqueness of the solution:
the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ### Step 3: the upper bound -/

/-- **The upper bound** `eq:u-upper` (graph node `thm:stationary-bounds#positive-moser`, Step 3,
l.1781–1838): for `n ≥ 2` there is `C_b > 0`, depending only on `n` and `b`, such that `u ≤ C_b`
everywhere, for every `ε > 0` and every normalized smooth solution `u` of `eq:stationary-approx`.
The Moser iteration runs along `p_k = μ^{k+1}`, with `μ` the Sobolev exponent of `eq:mu-def`, from
the seed `eq:u-seed`. -/
theorem exists_forall_le_of_isCorrectedStationaryDensity (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ x, u x ≤ C := by
  have hμ : 1 < sobolevExponent n := one_lt_sobolevExponent hn
  -- the one-step gain, the iteration from `p₀ = μ` and the seed `‖u‖_{L^μ} ≤ C_seed`
  obtain ⟨CS, hCS, hgain⟩ := exists_eLpNorm_mul_sobolevExponent_le hn hb hb_per hb_div
  obtain ⟨P, hP, hiter⟩ :=
    exists_abs_le_of_moser_iteration (n := n) hμ (zero_lt_one.trans hμ) hCS
  obtain ⟨Cseed, hseed⟩ := exists_eLpNorm_sobolevExponent_le hn hb hb_per hb_div
  have hPC : 0 ≤ P * Cseed := mul_nonneg (zero_le_one.trans hP) Cseed.coe_nonneg
  refine ⟨P * Cseed + 1, by linarith, fun ε hε u hu x => ?_⟩
  -- the gain at `p_k = μᵏ μ > 1`
  have hstep : ∀ k : ℕ,
      eLpNorm u (ENNReal.ofReal (sobolevExponent n ^ k * sobolevExponent n * sobolevExponent n))
          torusVolume ≤
        ENNReal.ofReal ((CS * (sobolevExponent n ^ k * sobolevExponent n + 1)) ^
            (sobolevExponent n ^ k * sobolevExponent n)⁻¹) *
          eLpNorm u (ENNReal.ofReal (sobolevExponent n ^ k * sobolevExponent n)) torusVolume :=
    fun k => hgain ε hε u hu _ (one_lt_mul_of_le_of_lt (one_le_pow₀ hμ.le) hμ)
  -- the seed `‖u‖_{L^μ} ≤ C_seed`
  have hseed' : eLpNorm u (ENNReal.ofReal (sobolevExponent n)) torusVolume ≤
      ENNReal.ofReal (Cseed : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact (hseed ε hε u hu).2
  have h : |u x| ≤ P * Cseed :=
    hiter u hu.1.continuous hu.2.1 hstep Cseed Cseed.coe_nonneg hseed' x
  linarith [le_abs_self (u x)]

/-! ### Step 4: the anchor set and the inverse seed -/

/-- **The anchor set** `eq:anchor-set` (graph node `thm:stationary-bounds#anchor-set`, Step 4,
l.1840–1858): for `n ≥ 2` there is `C_b > 0`, depending only on `n` and `b`, such that for every
`ε > 0` and every normalized smooth solution `u` of `eq:stationary-approx`, `u ≤ C_b` and
`E = {u ≥ 1/2}` has `|E| ≥ m_b = 1/(2C_b)`. -/
theorem exists_forall_le_and_ofReal_le_torusVolume_of_isCorrectedStationaryDensity (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      (∀ x, u x ≤ C) ∧ ENNReal.ofReal (1 / (2 * C)) ≤ torusVolume {x | 1 / 2 ≤ u x} := by
  obtain ⟨C, hC, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  exact ⟨C, hC, fun ε hε u hu => ⟨hle ε hε u hu,
    ofReal_one_div_two_mul_le_torusVolume_setOf hu.1.continuous hC (hle ε hε u hu) hu.2.2.2⟩⟩

/-- **The inverse seed** `eq:inverse-seed` (graph node `thm:stationary-bounds#inverse-seed`, Step
4, l.1895–1943): for `n ≥ 2` there are `p₀ ∈ (0, 1]` and `C_b ≥ 0`, depending only on `n` and `b`,
such that `‖u⁻¹‖_{L^{p₀}} ≤ C_b` for every `ε > 0` and every normalized smooth solution `u` of
`eq:stationary-approx`. The inverse seed for a given upper bound is applied to the bound
`eq:u-upper`. -/
theorem exists_eLpNorm_inv_le (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
        eLpNorm (fun x => (u x)⁻¹) (ENNReal.ofReal p₀) torusVolume ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨p₀, hp₀, hp₀1, K, hK, hseed⟩ := exists_eLpNorm_inv_le_of_forall_le hb hb_per hb_div hC
  exact ⟨p₀, hp₀, hp₀1, K, hK, fun ε hε u hu => hseed ε hε u hu (hle ε hε u hu)⟩

/-! ### Step 5: the lower bound -/

/-- **The lower bound** (graph node `thm:stationary-bounds#negative-moser`, Step 5, l.1945–1959):
for `n ≥ 2` there is `C_b > 0`, depending only on `n` and `b`, such that `u⁻¹ ≤ C_b` everywhere, for
every `ε > 0` and every normalized smooth solution `u` of `eq:stationary-approx`. The Moser
iteration for `u⁻¹` runs along `p_k = μᵏ p₀`, with `μ` the Sobolev exponent of `eq:mu-def` and
`p₀` the exponent of `eq:inverse-seed`, from that seed. -/
theorem exists_forall_inv_le_of_isCorrectedStationaryDensity (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ x, (u x)⁻¹ ≤ C := by
  have hμ : 1 < sobolevExponent n := one_lt_sobolevExponent hn
  -- the seed `‖u⁻¹‖_{L^{p₀}} ≤ K`, the one-step gain and the iteration from `p₀`
  obtain ⟨p₀, hp₀, -, K, hK, hseed⟩ := exists_eLpNorm_inv_le hn hb hb_per hb_div
  obtain ⟨CN, hCN, hgain⟩ := exists_eLpNorm_inv_mul_sobolevExponent_le hn hb hb_per hb_div
  obtain ⟨P, hP, hiter⟩ := exists_abs_le_of_moser_iteration (n := n) hμ hp₀ hCN
  have hPK : 0 ≤ P * K := mul_nonneg (zero_le_one.trans hP) hK
  refine ⟨P * K + 1, by linarith, fun ε hε u hu x => ?_⟩
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  -- `u⁻¹` is continuous and periodic
  have hcont : Continuous fun x => (u x)⁻¹ := hu.1.continuous.inv₀ fun x => (hpos x).ne'
  have hper : IsPeriodic fun x => (u x)⁻¹ := fun z x => by
    simp only [hu.2.1 z x]
  -- the gain at `p_k = μᵏ p₀ > 0`
  have hstep : ∀ k : ℕ,
      eLpNorm (fun x => (u x)⁻¹) (ENNReal.ofReal (sobolevExponent n ^ k * p₀ * sobolevExponent n))
          torusVolume ≤
        ENNReal.ofReal ((CN * (sobolevExponent n ^ k * p₀ + 1)) ^ (sobolevExponent n ^ k * p₀)⁻¹) *
          eLpNorm (fun x => (u x)⁻¹) (ENNReal.ofReal (sobolevExponent n ^ k * p₀)) torusVolume :=
    fun k => hgain ε hε u hu _ (mul_pos (pow_pos (zero_lt_one.trans hμ) k) hp₀)
  have h : |(u x)⁻¹| ≤ P * K := hiter _ hcont hper hstep K hK (hseed ε hε u hu) x
  linarith [le_abs_self (u x)⁻¹]

/-! ### The gradient bound -/

/-- **The gradient bound** `eq:u-H1` (graph node `thm:stationary-bounds#gradient-bound`,
l.1962–1972): for `n ≥ 2` there is a finite `C_b`, depending only on `n` and `b`, such that
`‖∇ₓ u‖_{L²} ≤ C_b` for every `ε > 0` and every normalized smooth solution `u` of
`eq:stationary-approx`, since `∇ₓ u = u ∇ₓ log u`, `u ≤ C_b` by `eq:u-upper` and
`‖∇ₓ log u‖_{L²}` is bounded by `eq:log-u-H1`. -/
theorem exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      torusL2Norm (∇ u) ≤ C := by
  obtain ⟨C, -, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨CL, hCL⟩ := exists_torusL2Norm_gradient_log_le hb hb_per hb_div
  refine ⟨C.toNNReal * CL, fun ε hε u hu => ?_⟩
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  -- pointwise, `|∇ₓu| = u |∇ₓ log u| ≤ C_b |∇ₓ log u|`, since `∇ₓ log u = u⁻¹ ∇ₓu`
  have hpt : ∀ x, ‖∇ u x‖ ≤ C * ‖∇ (fun x' => Real.log (u x')) x‖ := fun x => by
    have hux := hpos x
    rw [gradient_comp (Real.differentiableAt_log hux.ne') (hu1.differentiable one_ne_zero x),
      Real.deriv_log, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hux]
    calc ‖∇ u x‖ = u x * ((u x)⁻¹ * ‖∇ u x‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hux.ne', one_mul]
      _ ≤ C * ((u x)⁻¹ * ‖∇ u x‖) :=
          mul_le_mul_of_nonneg_right (hle ε hε u hu x)
            (mul_nonneg (inv_nonneg.2 hux.le) (norm_nonneg _))
  have h : torusL2Norm (∇ u) ≤
      ENNReal.ofReal C * torusL2Norm (∇ fun x' => Real.log (u x')) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (continuous_gradient hu1).aestronglyMeasurable
      (Filter.Eventually.of_forall hpt) 2
  calc torusL2Norm (∇ u) ≤ ENNReal.ofReal C * torusL2Norm (∇ fun x' => Real.log (u x')) := h
    _ ≤ ENNReal.ofReal C * CL := by
        gcongr
        exact hCL ε hε u hu
    _ = ↑(C.toNNReal * CL) := by
        rw [ENNReal.coe_mul]
        rfl

/-! ### The theorem -/

/-- **Uniform positivity and first derivatives** (`thm:stationary-bounds`, l.1640–1659, proof
l.1661–1973): for `n ≥ 2` there are constants `0 < c_b < C_b < ∞`, depending only on `n` and `b`,
such that for every `ε > 0` and every normalized smooth solution `u` of `eq:stationary-approx`,
`c_b ≤ u(x) ≤ C_b` at every point (`eq:u-uniform-positive`), `‖∇ₓ log u‖_{L²} ≤ C_b`
(`eq:log-u-H1`) and `‖∇ₓ u‖_{L²} ≤ C_b` (`eq:u-H1`). -/
theorem exists_stationary_bounds (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
        (∀ x, c ≤ u x ∧ u x ≤ C) ∧
          torusL2Norm (∇ fun x' => Real.log (u x')) ≤ ENNReal.ofReal C ∧
          torusL2Norm (∇ u) ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨C₄, hC₄, hinv⟩ :=
    exists_forall_inv_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨CL, hCL⟩ := exists_torusL2Norm_gradient_log_le hb hb_per hb_div
  obtain ⟨C₅, hC₅⟩ :=
    exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  have hc : 0 < C₄⁻¹ := inv_pos.2 hC₄
  have hCL0 : (0 : ℝ) ≤ CL := CL.coe_nonneg
  have hC₅0 : (0 : ℝ) ≤ C₅ := C₅.coe_nonneg
  refine ⟨C₄⁻¹, C₄⁻¹ + 1 + C₁ + CL + C₅, hc, by linarith, fun ε hε u hu =>
    ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · -- the lower bound: `u⁻¹ ≤ C₄` gives `C₄⁻¹ ≤ u`
    exact (inv_le_comm₀ (hu.pos hb hb_per hε x) hC₄).1 (hinv ε hε u hu x)
  · -- the upper bound `u ≤ C₁`
    linarith [hle ε hε u hu x]
  · -- `eq:log-u-H1`
    calc torusL2Norm (∇ fun x' => Real.log (u x')) ≤ CL := hCL ε hε u hu
      _ = ENNReal.ofReal CL := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (C₄⁻¹ + 1 + C₁ + CL + C₅) := ENNReal.ofReal_le_ofReal (by linarith)
  · -- `eq:u-H1`
    calc torusL2Norm (∇ u) ≤ C₅ := hC₅ ε hε u hu
      _ = ENNReal.ofReal C₅ := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (C₄⁻¹ + 1 + C₁ + CL + C₅) := ENNReal.ofReal_le_ofReal (by linarith)

end StationaryKFP
