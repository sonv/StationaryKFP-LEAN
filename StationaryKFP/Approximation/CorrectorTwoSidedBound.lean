/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Approximation.CorrectorCoercivity
import StationaryKFP.Approximation.CorrectorNorm
import StationaryKFP.Macroscopic.StationaryBounds
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.L2NormIntegral

/-!
# Two-sided bounds for the corrector term

Graph node `eq:corrector-coercivity` of `main-ndim-projection.tex` (commit
`1f1676f`, l.3651–3663). For `n ≥ 2`, a smooth `ℤⁿ`-periodic drift `b` with `∇ₓ·b = 0` and
`ε > 0`, the kinetic corrector `g[u] = kineticCorrector b u (∇ u)` (`eq:intro-corrector`) of the
normalized smooth solution `u` of `eq:stationary-approx` satisfies
`(c_b/√2) ‖S‖_{L²} ≤ ‖g[u]‖_𝓗 ≤ C_b` (`exists_kineticCorrector_two_sided_bounds`). Here `c_b > 0`
is the lower constant of `eq:u-uniform-positive`, so `c_b ≤ u`, `S = strainRate b` is the
strain-rate tensor with `‖S‖²_{L²} = ∫ Σᵢⱼ Sᵢⱼ²` over the cell, and the norm of
`𝓗 = L²(M(y) dx dy)` is `eLpNorm · 2 gaussianPhaseMeasure` in `ℝ≥0∞`, as in
`eLpNorm_kineticCorrector_le` (`lem:corrector-coercivity`). The constants are chosen before `ε`
and `u` and depend only on `n` and `b`.

The route is the source's (l.3652–3654).
* The constants `0 < c_b < C₀` of `thm:stationary-bounds` (`exists_stationary_bounds`):
  `c_b ≤ u ≤ C₀` at every point, and `‖∇ₓu‖_{L²} ≤ C₀`.
* The lower bound. `u ∈ H¹(𝕋ⁿ)` with its classical gradient (`isPeriodicH1With_gradient`), so
  `g[u] ∈ 𝓗` (`memLp_kineticCorrector`) and `‖g[u]‖²_𝓗 = ∫ g[u]²`. By
  `eq:corrector-norm` (`integral_kineticCorrector_sq`),
  `‖g[u]‖²_𝓗 = ‖∇ₓu + uc‖²_{L²} + ½ ‖u S‖²_{L²} ≥ ½ ‖u S‖²_{L²} ≥ (c_b²/2) ‖S‖²_{L²}`, because
  `0 < c_b ≤ u`.
* The upper bound. `‖g[u]‖_𝓗 ≤ C_g ‖u‖_{H¹}` (`eLpNorm_kineticCorrector_le`), and
  `‖u‖_{H¹} ≤ √2 C₀`: `0 < u ≤ C₀` on the cell, which has volume `1`, gives `‖u‖_{L²} ≤ C₀`, and
  `‖∇ₓu‖_{L²} ≤ C₀`. So `C_b = max(C_g, 0) √(C₀² + C₀²)` serves; the maximum is taken because the
  real constant `C_g` of `eLpNorm_kineticCorrector_le` is not asserted to be nonnegative.

The source states the display for `0 < ε ≤ 1`. No step uses `ε ≤ 1`, since
`exists_stationary_bounds` (`thm:stationary-bounds`) holds for every `ε > 0`, and the target is
stated for every `ε > 0`.

The smoothness and the periodicity of the solution `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`). Its positivity enters through the
lower bound `c_b ≤ u` of `exists_stationary_bounds`, whose proof uses
`IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem,
the strong maximum principle, elliptic regularity, or the existence or uniqueness of the solution:
the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- The entries of the strain-rate tensor `S` of a smooth flow are continuous. -/
private theorem continuous_strainRate_apply {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (i j : Fin n) : Continuous fun x => strainRate b x i j := by
  have hJ (i j : Fin n) : Continuous fun x => jacobianEntry b x i j :=
    (PiLp.continuous_apply 2 _ i).comp
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ((hJ i j).add (hJ j i)).div_const 2

/-- The `L²` norm of a square integrable real function is the square root of the integral of its
square. -/
private theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow,
    ENNReal.toReal_ofNat, one_div]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **Two-sided bounds for the corrector term** (graph node `eq:corrector-coercivity`,
l.3651–3663): for `n ≥ 2` there are `c_b > 0` and `C_b`, depending only on `n` and `b`, such that
for every `ε > 0` the normalized smooth solution `u` of `eq:stationary-approx` satisfies
`c_b ≤ u`, the lower bound of `eq:u-uniform-positive`, and `(c_b/√2) ‖S‖_{L²} ≤ ‖g[u]‖_𝓗 ≤ C_b`,
where `S` is the strain-rate tensor of `b`. -/
theorem exists_kineticCorrector_two_sided_bounds (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      (∀ x, c ≤ u x) ∧
        ENNReal.ofReal (c / Real.sqrt 2 *
            Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume)) ≤
          eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure ∧
        eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hbd⟩ := exists_stationary_bounds hn hb hb_per hb_div
  obtain ⟨Cg, hCg⟩ := eLpNorm_kineticCorrector_le hb hb_per
  have hC₀ : 0 < C₀ := hc₀.trans hc₀C₀
  refine ⟨c₀, max Cg 0 * Real.sqrt (C₀ ^ 2 + C₀ ^ 2), hc₀, fun ε hε u hu => ?_⟩
  obtain ⟨hcu, -, hgrad⟩ := hbd ε hε u hu
  have hH1 : IsPeriodicH1With u (∇ u) := isPeriodicH1With_gradient (hu.1.of_le (by simp)) hu.2.1
  refine ⟨fun x => (hcu x).1, ?_, ?_⟩
  · -- The lower bound, from `eq:corrector-norm` and `c₀ ≤ u`.
    have hS (i j : Fin n) := continuous_strainRate_apply hb i j
    have hI : Integrable (fun x => ∑ i, ∑ j, strainRate b x i j ^ 2) torusVolume :=
      integrable_torusVolume_of_continuous (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hS i j).pow 2)
    have huS : Integrable (fun x => ∑ i, ∑ j, (u x * strainRate b x i j) ^ 2) torusVolume :=
      integrable_torusVolume_of_continuous (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hu.1.continuous.mul (hS i j)).pow 2)
    have hI0 : 0 ≤ ∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        sq_nonneg _
    have hW0 : 0 ≤ ∫ x, ‖∇ u x + u x • acceleration b x‖ ^ 2 ∂torusVolume :=
      integral_nonneg fun x => sq_nonneg _
    -- `c₀² ‖S‖²_{L²} ≤ ‖u S‖²_{L²}`, since `0 < c₀ ≤ u`.
    have hmono : c₀ ^ 2 * ∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume ≤
        ∫ x, ∑ i, ∑ j, (u x * strainRate b x i j) ^ 2 ∂torusVolume := by
      rw [← integral_const_mul]
      refine integral_mono (hI.const_mul _) huS fun x => ?_
      have hu2 : c₀ ^ 2 ≤ u x ^ 2 := pow_le_pow_left₀ hc₀.le (hcu x).1 2
      simp only [Finset.mul_sum, mul_pow]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_kineticCorrector hb hb_per hH1),
      integral_kineticCorrector_sq hb hb_per hH1]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hI0]
    linarith
  · -- The upper bound, from `‖g[u]‖_𝓗 ≤ C_g ‖u‖_{H¹}` and `‖u‖_{H¹} ≤ √2 C₀`.
    have hbound (x : Vec n) : ‖u x‖ ≤ C₀ := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hcu x).1, (hcu x).2]
    have hu0 : torusL2Norm u ≤ ENNReal.ofReal C₀ := by
      change eLpNorm u 2 torusVolume ≤ _
      have h := eLpNorm_le_of_ae_bound (p := 2) hu.1.continuous.aestronglyMeasurable
        (ae_of_all torusVolume hbound)
      rwa [Measure.restrict_apply_univ, volume_unitCube, ENNReal.one_rpow, one_mul] at h
    have hK : 0 ≤ C₀ ^ 2 + C₀ ^ 2 := by positivity
    have hH : h1Norm u (∇ u) ≤ ENNReal.ofReal (Real.sqrt (C₀ ^ 2 + C₀ ^ 2)) := by
      change (torusL2Norm u ^ 2 + torusL2Norm (∇ u) ^ 2) ^ (1 / 2 : ℝ) ≤ _
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hK (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow hC₀.le]
      gcongr
    calc eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure
        ≤ ENNReal.ofReal Cg * h1Norm u (∇ u) := hCg u (∇ u) hH1
      _ ≤ ENNReal.ofReal (max Cg 0) * ENNReal.ofReal (Real.sqrt (C₀ ^ 2 + C₀ ^ 2)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hH
      _ = ENNReal.ofReal (max Cg 0 * Real.sqrt (C₀ ^ 2 + C₀ ^ 2)) :=
          (ENNReal.ofReal_mul (le_max_right _ _)).symm

end StationaryKFP
