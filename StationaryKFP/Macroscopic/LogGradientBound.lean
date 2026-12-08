/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.TestedEquation
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic `H¹` estimate for the stationary density

Step 1 of the proof of `thm:stationary-bounds` in `main-ndim-projection.tex` (commit `1f1676f`),
graph node `thm:stationary-bounds#log-H1`: the logarithmic `H¹` estimate `eq:log-u-H1`
(l.1649–1653, proof l.1703–1736). For smooth periodic `b` with `∇ₓ·b = 0`,
`c = (D_x b) b`, `ε > 0` and a normalized smooth solution `u` of `eq:stationary-approx`
(l.228–231), with `w = log u`, this module proves:
* `IsCorrectedStationaryDensity.integral_norm_gradient_log_sq_add_inner_eq_zero`: the identity
  `0 = ‖∇ₓw‖²_{L²} + ∫_{𝕋ⁿ} c·∇ₓw dx` (l.1703–1729);
* `IsCorrectedStationaryDensity.integral_norm_gradient_log_sq_le`: the squared estimate
  `‖∇ₓw‖²_{L²} ≤ ‖c‖²_{L²}` (l.1730–1736);
* `IsCorrectedStationaryDensity.torusL2Norm_gradient_log_le`: the estimate `eq:log-u-H1` with the
  constant `‖c‖_{L²}`, that is `‖∇ₓw‖_{L²} ≤ ‖c‖_{L²}` for the frozen norm `torusL2Norm`;
* `exists_torusL2Norm_gradient_log_le`: `eq:log-u-H1` uniformly in `ε`: one finite constant
  `C_b = ‖c‖_{L²}`, chosen before `ε` and `u` and depending only on `b`, satisfies
  `‖∇ₓw‖_{L²} ≤ C_b` for every `ε > 0` and every normalized smooth solution `u`.

All four hold at every fixed `ε > 0`; the source uses them for `0 < ε ≤ 1`.

The source tests `eq:stationary-u` against `u⁻¹` (l.1704). Here this is the tested equation
`IsCorrectedStationaryDensity.integral_deriv_mul_diffusionOperator_eq_zero` (in
`Macroscopic/TestedEquation`) at `Φ = log`, which is smooth on `(0, ∞)` with `Φ'(s) = s⁻¹` and
`Φ''(s) = −s⁻²`: the transport term vanishes by `eq:drift-cancellation` with `Φ(s) = log s`
(l.1721–1722), and the integration by parts gives `∫_{𝕋ⁿ} u⁻² (|∇ₓu|² + u c·∇ₓu) dx = 0`. The
chain rule `gradient_comp` at the point `u(x) > 0` gives `∇ₓw = u⁻¹ ∇ₓu`, so this integrand is
`|∇ₓw|² + c·∇ₓw`, which is the identity. The estimate is the source's Cauchy–Schwarz step
(l.1730–1735): by the identity and `−c·∇ₓw ≤ |c| |∇ₓw|`,
`‖∇ₓw‖²_{L²} = −∫_{𝕋ⁿ} c·∇ₓw dx ≤ ∫_{𝕋ⁿ} |c| |∇ₓw| dx ≤ ‖c‖_{L²} ‖∇ₓw‖_{L²}` (Hölder's inequality
with `p = q = 2`), and dividing by `‖∇ₓw‖_{L²}` when it is positive gives `‖∇ₓw‖_{L²} ≤ ‖c‖_{L²}`
(l.1736). Every integrand here is continuous, and the cell has volume `1`, so every integral
exists and is the norm it names (`memLp_torus_of_continuous`); in particular `‖c‖_{L²}` is finite,
since `c` is continuous.

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity, which makes `w = log u` smooth and
periodic (`IsCorrectedStationaryDensity.contDiff_comp`) and `u⁻¹` an admissible test function, is
the proved `IsCorrectedStationaryDensity.pos` (the Kato–Hopf route). Nothing here
assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the
existence or uniqueness of the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Integrals and norms of continuous functions on the torus -/

/-- A continuous function is integrable on `𝕋ⁿ`. -/
private theorem integrable_torus_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume :=
  (memLp_torus_of_continuous hg).integrable one_le_two

/-- `‖g‖_{L²(𝕋ⁿ)} = (∫_{𝕋ⁿ} |g|² dx)^{1/2}` for a continuous vector field `g`. -/
private theorem torusL2Norm_eq_ofReal_sqrt_integral {g : Vec n → Vec n} (hg : Continuous g) :
    torusL2Norm g = ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume)) := by
  change eLpNorm g 2 torusVolume = _
  rw [(memLp_torus_of_continuous hg).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  norm_num

/-- **Cauchy–Schwarz** on `𝕋ⁿ` for continuous vector fields `f` and `g`:
`∫_{𝕋ⁿ} |f| |g| dx ≤ (∫_{𝕋ⁿ} |f|² dx)^{1/2} (∫_{𝕋ⁿ} |g|² dx)^{1/2}`, Hölder's inequality with
`p = q = 2`. -/
private theorem integral_norm_mul_norm_le_sqrt_mul_sqrt {f g : Vec n → Vec n}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂torusVolume ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂torusVolume) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume) := by
  have hf2 : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) torusVolume := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_torus_of_continuous hf.norm
  have hg2 : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) torusVolume := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_torus_of_continuous hg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (g x)) hf2 hg2
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact h

/-- For `A, B ≥ 0`, `A ≤ √B √A` gives `A ≤ B`: divide by `√A` when `A > 0`. -/
private theorem le_of_le_sqrt_mul_sqrt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ Real.sqrt B * Real.sqrt A) : A ≤ B := by
  rcases hA.eq_or_lt with h0 | hA_pos
  · rw [← h0]
    exact hB
  · have hs : Real.sqrt A ≤ Real.sqrt B := by
      refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hA_pos)
      rw [Real.mul_self_sqrt hA]
      exact h
    exact (Real.sqrt_le_sqrt_iff hB).1 hs

/-! ### The logarithm of the solution -/

/-- `log` is smooth on `(0, ∞)`. -/
private theorem contDiffOn_log_Ioi {k : WithTop ℕ∞} : ContDiffOn ℝ k Real.log (Set.Ioi 0) :=
  Real.contDiffOn_log.mono fun _ hs => (Set.mem_Ioi.1 hs).ne'

/-- `∇ₓ log u` is continuous for a normalized smooth solution `u`, since `log u` is `C¹`. -/
private theorem IsCorrectedStationaryDensity.continuous_gradient_log {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    Continuous (∇ fun x' => Real.log (u x')) :=
  continuous_gradient (hu.contDiff_comp hb hb_per hε (k := 1) contDiffOn_log_Ioi).1

/-- The chain rule for `w = log u` at a point where `u > 0`: `∇ₓw = u⁻¹ ∇ₓu`. -/
private theorem gradient_log_comp {u : Vec n → ℝ} {x : Vec n} (hux : 0 < u x)
    (hu : DifferentiableAt ℝ u x) :
    ∇ (fun x' => Real.log (u x')) x = (u x)⁻¹ • ∇ u x := by
  rw [gradient_comp (Real.differentiableAt_log hux.ne') hu, Real.deriv_log]

/-- The integrand of the tested equation at `Φ = log`: where `u > 0`, with `w = log u`,
`Φ''(u) (|∇ₓu|² + u c·∇ₓu) = −u⁻² (|∇ₓu|² + u c·∇ₓu) = −(|∇ₓw|² + c·∇ₓw)`. -/
private theorem deriv_deriv_log_mul_eq {u : Vec n → ℝ} {x : Vec n} (hux : 0 < u x)
    (hu : DifferentiableAt ℝ u x) (c : Vec n) :
    deriv (deriv Real.log) (u x) * (‖∇ u x‖ ^ 2 + u x * ⟪c, ∇ u x⟫) =
      -(‖∇ (fun x' => Real.log (u x')) x‖ ^ 2 + ⟪c, ∇ (fun x' => Real.log (u x')) x⟫) := by
  rw [Real.deriv_log', deriv_inv, gradient_log_comp hux hu, norm_smul, real_inner_smul_right,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-! ### Step 1: the logarithmic identity and the logarithmic `H¹` estimate -/

/-- **The logarithmic identity** (graph node `thm:stationary-bounds#log-H1`, Step 1 of the proof
of `thm:stationary-bounds`, l.1703–1729): for smooth periodic `b` with `∇ₓ·b = 0`, `ε > 0` and a
normalized smooth solution `u` of `eq:stationary-approx`, with `w = log u` and `c = (D_x b) b`,
`0 = ‖∇ₓw‖²_{L²} + ∫_{𝕋ⁿ} c·∇ₓw dx`. It is the stationary equation tested against `u⁻¹`
(l.1704), whose transport term vanishes by `eq:drift-cancellation` with `Φ(s) = log s`
(l.1721–1722). -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_log_sq_add_inner_eq_zero
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    (∫ x, ‖∇ (fun x' => Real.log (u x')) x‖ ^ 2 ∂torusVolume)
      + ∫ x, ⟪acceleration b x, ∇ (fun x' => Real.log (u x')) x⟫ ∂torusVolume = 0 := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hud : Differentiable ℝ u := hu.1.differentiable (by simp)
  -- the tested equation at `Φ = log`: `∫ Φ''(u) (|∇u|² + u c·∇u) = 0`
  have hT := (hu.integral_deriv_mul_diffusionOperator_eq_zero hb hb_per hb_div hε
    contDiffOn_log_Ioi).2
  have hgw := hu.continuous_gradient_log hb hb_per hε
  have hc : Continuous (acceleration b) := continuous_acceleration (hb.of_le (by simp))
  rw [← integral_add (integrable_torus_of_continuous (hgw.norm.fun_pow 2))
    (integrable_torus_of_continuous (hc.inner hgw)), ← neg_eq_zero, ← integral_neg]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans hT
  exact (deriv_deriv_log_mul_eq (hpos x) (hud x) (acceleration b x)).symm

/-- **The logarithmic `H¹` estimate, squared** (graph node `thm:stationary-bounds#log-H1`,
`eq:log-u-H1`, l.1649–1653, proof l.1730–1736): for smooth periodic `b` with `∇ₓ·b = 0`, `ε > 0`
and a normalized smooth solution `u` of `eq:stationary-approx`, `‖∇ₓ log u‖²_{L²} ≤ ‖c‖²_{L²}`,
where `c = (D_x b) b`. With `w = log u`, the logarithmic identity and the Cauchy–Schwarz
inequality give `‖∇ₓw‖²_{L²} ≤ ‖c‖_{L²} ‖∇ₓw‖_{L²}` (l.1731–1735). -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_log_sq_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    ∫ x, ‖∇ (fun x' => Real.log (u x')) x‖ ^ 2 ∂torusVolume ≤
      ∫ x, ‖acceleration b x‖ ^ 2 ∂torusVolume := by
  have h0 := hu.integral_norm_gradient_log_sq_add_inner_eq_zero hb hb_per hb_div hε
  have hgw := hu.continuous_gradient_log hb hb_per hε
  have hc : Continuous (acceleration b) := continuous_acceleration (hb.of_le (by simp))
  refine le_of_le_sqrt_mul_sqrt (integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _) ?_
  -- `‖∇w‖² = −∫ c·∇w ≤ ∫ |c| |∇w| ≤ ‖c‖ ‖∇w‖`
  calc ∫ x, ‖∇ (fun x' => Real.log (u x')) x‖ ^ 2 ∂torusVolume
      = -∫ x, ⟪acceleration b x, ∇ (fun x' => Real.log (u x')) x⟫ ∂torusVolume := by
        linarith
    _ ≤ ∫ x, ‖acceleration b x‖ * ‖∇ (fun x' => Real.log (u x')) x‖ ∂torusVolume := by
        rw [← integral_neg]
        exact integral_mono (integrable_torus_of_continuous (hc.inner hgw).fun_neg)
          (integrable_torus_of_continuous (hc.norm.fun_mul hgw.norm))
          fun x => (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := integral_norm_mul_norm_le_sqrt_mul_sqrt hc hgw

/-- **The logarithmic `H¹` estimate** `eq:log-u-H1` (graph node `thm:stationary-bounds#log-H1`,
l.1649–1653, proof l.1730–1736): for smooth periodic `b` with `∇ₓ·b = 0`, `ε > 0` and a
normalized smooth solution `u` of `eq:stationary-approx`, `‖∇ₓ log u‖_{L²} ≤ ‖c‖_{L²}`, where
`c = (D_x b) b`. -/
theorem IsCorrectedStationaryDensity.torusL2Norm_gradient_log_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    torusL2Norm (∇ fun x' => Real.log (u x')) ≤ torusL2Norm (acceleration b) := by
  have hc : Continuous (acceleration b) := continuous_acceleration (hb.of_le (by simp))
  rw [torusL2Norm_eq_ofReal_sqrt_integral (hu.continuous_gradient_log hb hb_per hε),
    torusL2Norm_eq_ofReal_sqrt_integral hc]
  exact ENNReal.ofReal_le_ofReal
    (Real.sqrt_le_sqrt (hu.integral_norm_gradient_log_sq_le hb hb_per hb_div hε))

/-- **The logarithmic `H¹` estimate, uniformly in `ε`** (graph node
`thm:stationary-bounds#log-H1`, `eq:log-u-H1`, l.1649–1653): for smooth periodic `b` with
`∇ₓ·b = 0` there is a finite constant `C_b`, depending only on `b` (it is `‖c‖_{L²}` with
`c = (D_x b) b`), such that `‖∇ₓ log u‖_{L²} ≤ C_b` for every `ε > 0` and every normalized smooth
solution `u` of `eq:stationary-approx`. -/
theorem exists_torusL2Norm_gradient_log_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      torusL2Norm (∇ fun x' => Real.log (u x')) ≤ C := by
  have hc : Continuous (acceleration b) := continuous_acceleration (hb.of_le (by simp))
  -- `C_b = ‖c‖_{L²}`, finite since `c` is continuous; it is chosen before `ε` and `u`
  have hfin : torusL2Norm (acceleration b) ≠ ⊤ := (memLp_torus_of_continuous hc).eLpNorm_ne_top
  refine ⟨(torusL2Norm (acceleration b)).toNNReal, fun ε hε u hu => ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  exact hu.torusL2Norm_gradient_log_le hb hb_per hb_div hε

end StationaryKFP
