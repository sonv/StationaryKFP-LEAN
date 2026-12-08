/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Approximation.Commutator
import StationaryKFP.Approximation.ResidualBound
import StationaryKFP.Approximation.ResidualGradientBound
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Calculus.FrobeniusBound
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.StationaryBounds
import StationaryKFP.Macroscopic.StationaryH3Estimate
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.L2NormIntegral

/-!
# The `H²` bound and the residual bounds for the stationary density

For `n ≥ 2`, a smooth `ℤⁿ`-periodic drift `b` with `∇ₓ·b = 0`, `0 < ε ≤ 1` and the normalized smooth
solution `u` of `eq:stationary-approx` (l.228–231) of `main-ndim-projection.tex` (commit `1f1676f`),
this module proves:
* `exists_h2_sq_le_div`, the `H²` bound (graph node `lem:stationary-residual-bound#u-H2`,
  l.3369–3379): `‖u‖²_{H²} = ‖u‖²_{L²} + ‖∇ₓu‖²_{L²} + ‖D²ₓu‖²_{L²} ≤ C_b ε⁻¹`;
* `exists_integral_stationaryResidual_sq_le_div`, the lemma `lem:stationary-residual-bound`
  (`eq:stationary-residual-final-bound`, l.3265–3274, proof l.3276–3382): the residual
  `R_u^ε = G u + 𝒯 g[u]` satisfies `‖R_u^ε‖²_𝓗 ≤ C_b ε⁻¹`;
* `exists_sum_integral_positionPartial_stationaryResidual_sq_le_div_sq`, the lemma
  `lem:stationary-residual-gradient-bound` (`eq:stationary-residual-gradient-bound`,
  l.3384–3393, proof l.3395–3449), squared: `‖∇ₓR_u^ε‖²_𝓗 ≤ C_b ε⁻²`.
Each constant is chosen before `ε` and `u` and depends only on `n` and `b`. Squared norms are
real integrals: `‖f‖²_{L²} = ∫ f²` over `torusVolume`, `‖F‖²_𝓗 = ∫ F²` and
`‖∇ₓF‖²_𝓗 = Σₖ ∫ (∂ₖF)²` over `gaussianPhaseMeasure`, with `∂ₖ = positionPartial k` taken at fixed
centered velocity. Matrix and tensor norms are Frobenius norms (l.450), `|D²ₓu|² = Σᵢⱼ (∂ᵢ∂ⱼu)²`
and `|D³ₓu|² = Σᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)²`, written with iterated `fderiv` at the coordinate vectors. The
source's bound `‖∇ₓR_u^ε‖_𝓗 ≤ C_b ε⁻¹` is stated squared, which is equivalent.

The routes are the source's.
* `#u-H2` (l.3369–3379). Of `thm:stationary-bounds`, the upper half `u ≤ C₀`
  of `eq:u-uniform-positive` (`eq:u-upper`, `exists_forall_le_of_isCorrectedStationaryDensity`)
  with `u > 0` gives `‖u‖²_{L²} ≤ C₀²`, because the cell has volume `1` (`volume_unitCube`), and
  `eq:u-H1` (`exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity`, read as a real
  integral with `integral_norm_sq_le_of_torusL2Norm_le`) gives `‖∇ₓu‖²_{L²} ≤ C₁²`. Of
  `lem:stationary-H3-estimate` (`exists_stationary_h3_estimate`),
  `eq:u-H2-eps` gives `ε ‖D²ₓu‖²_{L²} ≤ C₂`. Then `ε ≤ 1` gives
  `C₀² + C₁² + C₂ ε⁻¹ ≤ (C₀² + C₁² + C₂) ε⁻¹`.
* `lem:stationary-residual-bound`. `eq:stationary-residual-by-u-H2`
  (`exists_integral_stationaryResidual_sq_le`, graph node `lem:stationary-residual-bound#by-H2`,
  l.3360–3367) at `a = u` bounds `‖R_u^ε‖²_𝓗` by
  `C (∫ ‖D²ₓu‖² + ‖∇ₓu‖²_{L²} + ‖u‖²_{L²})`, with the operator norm `‖iteratedFDeriv ℝ 2 u x‖`.
  The operator norm is at most the Frobenius norm at every point
  (`norm_iteratedFDeriv_two_sq_le_sum_sq_second_partials`), so this is
  at most `C ‖u‖²_{H²}`, and `#u-H2` concludes (l.3380–3381).
* `lem:stationary-residual-gradient-bound`. The bound by the `H³` norm (graph node
  `lem:stationary-residual-gradient-bound#by-H3`, l.3440–3445),
  `exists_sum_integral_positionPartial_stationaryResidual_sq_le` at `a = u`, bounds
  `‖∇ₓR_u^ε‖²_𝓗` by `C (∫ ‖D³ₓu‖² + ∫ ‖D²ₓu‖² + ‖∇ₓu‖²_{L²} + ‖u‖²_{L²})`, with operator norms.
  The two bounds of `Calculus/FrobeniusBound` turn them into Frobenius norms,
  `eq:stationary-H3-estimate` (`exists_stationary_h3_estimate`) gives `‖D³ₓu‖²_{L²} ≤ C ε⁻²`,
  and `#u-H2` gives `‖u‖²_{H²} ≤ C ε⁻¹ ≤ C ε⁻²`, because `ε ≤ 1` (l.3446–3447).
Integrability over the cell comes from continuity (`integrable_torusVolume_of_continuous`).

The smoothness and the periodicity of the solution `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`), which is what the bounds of
`Approximation/ResidualBound` and `Approximation/ResidualGradientBound` need at `a = u`. Its
positivity, used for `‖u‖²_{L²} ≤ C`, is the proved `IsCorrectedStationaryDensity.pos`. Nothing here
assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the
existence or uniqueness of the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ### Frobenius integrands over the cell -/

/-- The Frobenius integrand `Σᵢⱼ (∂ᵢ∂ⱼu)²` of a smooth function is continuous. -/
private theorem continuous_sum_sq_second_partials {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun x => ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) ^ 2 := by
  have h : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hu).2).2.continuous
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((h.clm_apply continuous_const).clm_apply continuous_const).pow 2

/-- The Frobenius integrand `Σᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)²` of a smooth function is continuous. -/
private theorem continuous_sum_sq_third_partials {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun x => ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ^ 2 := by
  have h : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1
      (contDiff_infty_iff_fderiv.1 hu).2).2).2.continuous
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ =>
      (((h.clm_apply continuous_const).clm_apply continuous_const).clm_apply
        continuous_const).pow 2

/-- `∫ ‖D²u‖² ≤ ∫ |D²u|²` over the cell for a smooth `u`, with the operator norm on the left and
the Frobenius norm on the right (the bound of `Calculus/FrobeniusBound` at every point). -/
private theorem integral_norm_iteratedFDeriv_two_sq_le {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ∂torusVolume ≤
      ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume :=
  integral_mono
    (integrable_torusVolume_of_continuous
      ((hu.continuous_iteratedFDeriv (m := 2) (by simp)).norm.pow 2))
    (integrable_torusVolume_of_continuous (continuous_sum_sq_second_partials hu))
    fun x => norm_iteratedFDeriv_two_sq_le_sum_sq_second_partials (hu.of_le (by simp)) x

/-- `∫ ‖D³u‖² ≤ ∫ |D³u|²` over the cell for a smooth `u`, with the operator norm on the left and
the Frobenius norm on the right (the bound of `Calculus/FrobeniusBound` at every point). -/
private theorem integral_norm_iteratedFDeriv_three_sq_le {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∫ x, ‖iteratedFDeriv ℝ 3 u x‖ ^ 2 ∂torusVolume ≤
      ∫ x, ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ^ 2 ∂torusVolume :=
  integral_mono
    (integrable_torusVolume_of_continuous
      ((hu.continuous_iteratedFDeriv (m := 3) (by simp)).norm.pow 2))
    (integrable_torusVolume_of_continuous (continuous_sum_sq_third_partials hu))
    fun x => norm_iteratedFDeriv_three_sq_le_sum_sq_third_partials (hu.of_le (by simp)) x

/-! ### The `H²` bound -/

/-- The bounds of `thm:stationary-bounds` used by `#u-H2` (l.3369–3370): `‖u‖²_{L²} ≤ C`, from
`0 < u ≤ C_b` (`eq:u-upper`, with `IsCorrectedStationaryDensity.pos`) on a cell of volume `1`,
and `‖∇ₓu‖²_{L²} ≤ C` (`eq:u-H1`), for every `ε > 0`. -/
private theorem exists_integral_sq_add_integral_norm_gradient_sq_le (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∫ x, u x ^ 2 ∂torusVolume + ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume ≤ C := by
  obtain ⟨C₀, -, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨C₁, hC₁⟩ :=
    exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  refine ⟨C₀ ^ 2 + (C₁ : ℝ) ^ 2, by positivity, fun ε hε u hu => ?_⟩
  -- `‖u‖²_{L²} ≤ C₀²`, since `0 < u ≤ C₀` and the cell has volume `1`
  have hU : ∫ x, u x ^ 2 ∂torusVolume ≤ C₀ ^ 2 := by
    have hvol : (torusVolume : Measure (Vec n)).real Set.univ = 1 := by
      rw [measureReal_restrict_apply_univ, measureReal_def, volume_unitCube, ENNReal.toReal_one]
    calc ∫ x, u x ^ 2 ∂torusVolume ≤ ∫ _x, C₀ ^ 2 ∂torusVolume :=
          integral_mono (integrable_torusVolume_of_continuous (hu.1.continuous.fun_pow 2))
            (integrable_const (C₀ ^ 2)) fun x =>
              pow_le_pow_left₀ (hu.pos hb hb_per hε x).le (hle ε hε u hu x) 2
      _ = C₀ ^ 2 := by rw [integral_const, hvol, one_smul]
  -- `‖∇ₓu‖²_{L²} ≤ C₁²` (`eq:u-H1`)
  have hG : ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume ≤ (C₁ : ℝ) ^ 2 :=
    integral_norm_sq_le_of_torusL2Norm_le (continuous_gradient (contDiff_infty.1 hu.1 1))
      C₁.coe_nonneg ((hC₁ ε hε u hu).trans_eq ENNReal.ofReal_coe_nnreal.symm)
  exact add_le_add hU hG

/-- **The `H²` bound** (graph node `lem:stationary-residual-bound#u-H2`, l.3369–3379): for `n ≥ 2`
there is `C_b ≥ 0`, depending only on `n` and `b`, such that for every `0 < ε ≤ 1` the normalized
smooth solution `u` of `eq:stationary-approx` satisfies `‖u‖²_{H²} ≤ C_b ε⁻¹`, where
`‖u‖²_{H²} = ‖u‖²_{L²} + ‖∇ₓu‖²_{L²} + ‖D²ₓu‖²_{L²}` with the Frobenius norm of `D²ₓu`. The first
two terms are bounded by `thm:stationary-bounds`, and `ε ‖D²ₓu‖²_{L²}` by `eq:u-H2-eps`. -/
theorem exists_h2_sq_le_div (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        ∫ x, u x ^ 2 ∂torusVolume + ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume
          + ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume ≤ C / ε := by
  -- `‖u‖²_{L²} + ‖∇ₓu‖²_{L²} ≤ CL`, with `CL = C₀² + C₁²`
  obtain ⟨CL, hCL, hlow⟩ :=
    exists_integral_sq_add_integral_norm_gradient_sq_le hn hb hb_per hb_div
  obtain ⟨C₂, hC₂, h₂⟩ := exists_stationary_h3_estimate hn hb hb_per hb_div
  refine ⟨CL + C₂, add_nonneg hCL hC₂, fun ε hε hε1 u hu => ?_⟩
  have hL := hlow ε hε u hu
  -- `eq:u-H2-eps`: `ε ‖D²ₓu‖²_{L²} ≤ C₂`
  have hD := (h₂ ε hε hε1 u hu).1
  have hL0 : 0 ≤ ∫ x, u x ^ 2 ∂torusVolume + ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume :=
    add_nonneg (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  -- `ε ≤ 1`
  have hLε := mul_le_of_le_one_right hL0 hε1
  rw [le_div_iff₀ hε]
  linarith

/-! ### The residual bounds -/

/-- **The residual bound** `lem:stationary-residual-bound` (`eq:stationary-residual-final-bound`,
l.3265–3274, proof l.3276–3382): for `n ≥ 2` there is `C_b ≥ 0`, depending only on `n` and `b`,
such that for every `0 < ε ≤ 1` the residual `R_u^ε = G u + 𝒯 g[u]` of the normalized smooth
solution `u` of `eq:stationary-approx` satisfies `‖R_u^ε‖²_𝓗 ≤ C_b ε⁻¹`. It combines
`eq:stationary-residual-by-u-H2` (graph node `lem:stationary-residual-bound#by-H2`) with the `H²`
bound `lem:stationary-residual-bound#u-H2` (l.3380–3381). -/
theorem exists_integral_stationaryResidual_sq_le_div (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        ∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure ≤ C / ε := by
  obtain ⟨CR, hCR, hR⟩ := exists_integral_stationaryResidual_sq_le hb hb_per
  obtain ⟨CH, hCH, hH⟩ := exists_h2_sq_le_div hn hb hb_per hb_div
  refine ⟨CR * CH, mul_nonneg hCR hCH, fun ε hε hε1 u hu => ?_⟩
  -- the operator norm of `D²ₓu` is at most its Frobenius norm
  have h₂ := integral_norm_iteratedFDeriv_two_sq_le hu.1
  have hH' := hH ε hε hε1 u hu
  calc ∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure
      ≤ CR * (∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume
          + ∫ x, u x ^ 2 ∂torusVolume) := hR u hu.1 hu.2.1
    _ ≤ CR * (CH / ε) := mul_le_mul_of_nonneg_left (by linarith) hCR
    _ = CR * CH / ε := (mul_div_assoc _ _ _).symm

/-- **The bound for the gradient of the residual** `lem:stationary-residual-gradient-bound`
(`eq:stationary-residual-gradient-bound`, l.3384–3393, proof l.3395–3449): for `n ≥ 2` there is
`C_b ≥ 0`, depending only on `n` and `b`, such that for every `0 < ε ≤ 1` the residual `R_u^ε` of
the normalized smooth solution `u` of `eq:stationary-approx` satisfies `‖∇ₓR_u^ε‖²_𝓗 ≤ C_b ε⁻²`,
the square of `‖∇ₓR_u^ε‖_𝓗 ≤ C_b ε⁻¹`. It combines the bound by the `H³` norm (graph node
`lem:stationary-residual-gradient-bound#by-H3`, l.3440–3445) with `eq:stationary-H3-estimate` and
the `H²` bound `lem:stationary-residual-bound#u-H2` (l.3446–3447). -/
theorem exists_sum_integral_positionPartial_stationaryResidual_sq_le_div_sq (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        ∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2 ∂gaussianPhaseMeasure ≤
          C / ε ^ 2 := by
  obtain ⟨CR, hCR, hR⟩ := exists_sum_integral_positionPartial_stationaryResidual_sq_le hb hb_per
  obtain ⟨C₃, hC₃, h₃⟩ := exists_stationary_h3_estimate hn hb hb_per hb_div
  obtain ⟨CH, hCH, hH⟩ := exists_h2_sq_le_div hn hb hb_per hb_div
  refine ⟨CR * (C₃ + CH), mul_nonneg hCR (add_nonneg hC₃ hCH), fun ε hε hε1 u hu => ?_⟩
  -- the operator norms of `D³ₓu` and `D²ₓu` are at most their Frobenius norms
  have hD₃ := integral_norm_iteratedFDeriv_three_sq_le hu.1
  have hD₂ := integral_norm_iteratedFDeriv_two_sq_le hu.1
  -- `eq:stationary-H3-estimate`: `‖D³ₓu‖²_{L²} ≤ C₃ ε⁻²`
  have hF₃ := (h₃ ε hε hε1 u hu).2
  have hH' := hH ε hε hε1 u hu
  -- `‖u‖²_{H²} ≤ CH ε⁻¹ ≤ CH ε⁻²`, since `ε ≤ 1`
  have hεε : CH / ε ≤ CH / ε ^ 2 :=
    div_le_div_of_nonneg_left hCH (pow_pos hε 2) (sq_le hε.le hε1)
  calc ∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2 ∂gaussianPhaseMeasure
      ≤ CR * (∫ x, ‖iteratedFDeriv ℝ 3 u x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume
          + ∫ x, u x ^ 2 ∂torusVolume) := hR u hu.1 hu.2.1
    _ ≤ CR * (C₃ / ε ^ 2 + CH / ε ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hCR
    _ = CR * (C₃ + CH) / ε ^ 2 := by ring

end StationaryKFP
