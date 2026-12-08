/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Approximation.ErrorEquation
import StationaryKFP.Approximation.StationaryResidualBounds
import StationaryKFP.Approximation.StationaryResidualFirstMoment
import StationaryKFP.Kinetic.ProfileSmoothness
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Kinetic.SMClosure
import StationaryKFP.Kinetic.VelocityPolynomialSM
import StationaryKFP.Torus.L2NormIntegral

/-!
# The actual pair `(h^ε, R_u^ε)`

Two steps of the proof of `prop:refined-error` of `main-ndim-projection.tex` (commit `1f1676f`,
l.3541–3554, proof l.3556–3591). Here `ρ` is a normalized
smooth solution of `eq:stationary-kfp` with centered profile `φ`, `u` is the normalized smooth
solution of `eq:stationary-approx`, `h^ε = φ − (u + ε g[u])` is the error of
`prop:stationary-profile` and `R_u^ε = G u + 𝒯 g[u]` is the residual (`stationaryResidual b u`).
* `stationary_pair_hypotheses` (graph node `prop:refined-error#pair-hypotheses`, l.3557–3561):
  for every `ε > 0`, `h^ε, R_u^ε ∈ 𝒮_M`, and the pair satisfies `eq:stationary-pair-hypotheses`
  (l.2101–2108): `𝒯h^ε − ε⁻¹Lh^ε = −εR_u^ε`, `∫∫ h^ε M = 0` and `Π R_u^ε = 0`.
* `exists_source_size_stationaryResidual_le` (graph node `prop:refined-error#source-size`,
  `eq:actual-residual-rate`, l.3562–3579): for `n ≥ 2` there is `C_b ≥ 0`, depending only on `n`
  and `b`, such that for every `0 < ε ≤ 1`, `‖R_u^ε‖_𝓗 ≤ C_b ε^{−1/2}`,
  `‖∇ₓR_u^ε‖_𝓗 ≤ C_b ε⁻¹` and `‖∫ y R_u^ε M dy‖_{L²} ≤ C_b`, so the source size
  `𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}` of `eq:stationary-source-size`
  (l.2143–2152) satisfies `𝔖_ε[R_u^ε] ≤ C_b (ε^{5/2} + ε² + ε²) ≤ C_b ε²`, with one constant
  for all five bounds.
The norms are real: `‖R‖_𝓗 = (∫ R² dγ)^{1/2}`,
`‖∇ₓR‖_𝓗 = (Σₖ ∫ (∂ₖR)² dγ)^{1/2}` with `∂ₖ = positionPartial k`, and
`‖∫ y R M dy‖_{L²} = (∫ |∫ (R M) y dy|² dx)^{1/2}`, where `dγ = M(y) dx dy`
(`gaussianPhaseMeasure`), and `ε^{1/2}` is `Real.sqrt ε`.

The routes are the source's (l.3557–3579).
* `#pair-hypotheses`. `φ ∈ 𝒮_M` is R1's premise, and `u + ε g[u]` and `R_u^ε` are velocity
  polynomials with smooth periodic coefficients, hence in `𝒮_M` (`memSM_firstOrderProfile`,
  `memSM_stationaryResidual`), so `h^ε ∈ 𝒮_M` (`MemSM.sub`). The error equation,
  the zero mass and `Π R_u^ε = 0` are `prop:stationary-profile` (`stationary_profile_identities`),
  whose error equation reads `−(ε R)`.
* `#source-size`. The bounds `‖R_u^ε‖²_𝓗 ≤ C ε⁻¹`
  (`exists_integral_stationaryResidual_sq_le_div`), `‖∇ₓR_u^ε‖²_𝓗 ≤ C ε⁻²`
  (`exists_sum_integral_positionPartial_stationaryResidual_sq_le_div_sq`) and
  `Σᵢ ∫ Π(yᵢR_u^ε)² ≤ C`
  (`exists_sum_integral_maxwellianProjection_coord_mul_stationaryResidual_sq_le`) are the squares
  of `eq:actual-residual-rate`. Since `|∫ y R M dy|² = Σᵢ Π(yᵢR)²` at every `x`
  (`MemSM.norm_integral_mul_maxwellian_smul_sq`), the third is
  `‖∫ y R_u^ε M dy‖²_{L²} ≤ C`. Square roots give the three rates with
  `K = √C₁ + √C₂ + √C₃`; then `ε³ K ε^{−1/2} = K ε² ε^{1/2}`, `ε³ K ε⁻¹ = K ε²` and
  `ε^{1/2} ≤ 1` give `𝔖_ε[R_u^ε] ≤ K (ε^{5/2} + ε² + ε²) ≤ 3K ε²`, and `C_b = 3K` serves all
  five bounds.

The solution `u` is the source's own `u_ε`, given as `hu : IsCorrectedStationaryDensity b ε u`
(ruling R6, the given-solution route); in `#source-size` it is quantified after the constant, as
in the three residual bounds above, and no target here carries the weight premise.
The smoothness, the periodicity and the normalization of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`). Its positivity enters only through the three residual
bounds, which use the proved `IsCorrectedStationaryDensity.pos`. Nothing here
assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the
existence or uniqueness of the solution: the solution `u` is given. The membership
`MemSM (centeredProfile b ρ)` is the explicit premise of ruling R1, in place of
`lem:stationary-kinetic-smoothness`, and nothing assumes the Hairer–Pavliotis results or the
uniqueness of `ρ`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- **The actual pair satisfies the pair hypotheses** (graph node
`prop:refined-error#pair-hypotheses`, l.3557–3561): for every `ε > 0`, a normalized smooth
solution `ρ` of `eq:stationary-kfp` with centered profile `φ ∈ 𝒮_M` (R1) and the normalized
smooth solution `u` of `eq:stationary-approx`, the error `h^ε = φ − (u + ε g[u])` and the
residual `R_u^ε = G u + 𝒯 g[u]` lie in `𝒮_M` and satisfy `eq:stationary-pair-hypotheses`
(l.2101–2108): `𝒯h^ε − ε⁻¹Lh^ε = −εR_u^ε`, `∫∫ h^ε M = 0` and `Π R_u^ε = 0`. -/
theorem stationary_pair_hypotheses {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε)
    {ρ : Vec n × Vec n → ℝ} (hρ : IsKineticStationaryDensity b ε ρ)
    (hφ : MemSM (centeredProfile b ρ)) {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) :
    MemSM (fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) ∧
      MemSM (stationaryResidual b u) ∧
      (∀ p, transportOperator b (fun q => centeredProfile b ρ q - firstOrderProfile b ε u q) p
          - ε⁻¹ * ornsteinUhlenbeck (fun q => centeredProfile b ρ q - firstOrderProfile b ε u q) p
          = -ε * stationaryResidual b u p) ∧
      ∫ p, (centeredProfile b ρ p - firstOrderProfile b ε u p) ∂gaussianPhaseMeasure = 0 ∧
      ∀ x, maxwellianProjection (stationaryResidual b u) x = 0 := by
  obtain ⟨-, -, -, hprojR, heq, hmass⟩ :=
    stationary_profile_identities hb hb_per hb_div hε.ne' hρ hu
  refine ⟨hφ.sub (memSM_firstOrderProfile hb hb_per hu.1 hu.2.1 ε),
    memSM_stationaryResidual hb hb_per hu.1 hu.2.1, fun p => ?_, hmass, hprojR⟩
  rw [heq p, neg_mul]

/-- **The source size of the actual residual** (graph node `prop:refined-error#source-size`,
`eq:actual-residual-rate`, l.3562–3579): for `n ≥ 2` there is `C_b ≥ 0`, depending only on `n`
and `b`, such that for every `0 < ε ≤ 1` the residual `R = R_u^ε` of the normalized smooth
solution `u` of `eq:stationary-approx` satisfies `‖R‖_𝓗 ≤ C_b ε^{−1/2}`, `‖∇ₓR‖_𝓗 ≤ C_b ε⁻¹`
and `‖∫ y R M dy‖_{L²} ≤ C_b`, so the source size of `eq:stationary-source-size` (l.2143–2152),
`𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}`, satisfies
`𝔖_ε[R] ≤ C_b (ε^{5/2} + ε² + ε²) ≤ C_b ε²`. -/
theorem exists_source_size_stationaryResidual_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure) ≤
            C / Real.sqrt ε ∧
          Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
            ∂gaussianPhaseMeasure) ≤ C / ε ∧
          Real.sqrt (∫ x, ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2
            ∂torusVolume) ≤ C ∧
          ε ^ 3 * (Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
                ∂gaussianPhaseMeasure))
            + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2
              ∂torusVolume) ≤
            C * (ε ^ 2 * Real.sqrt ε + ε ^ 2 + ε ^ 2) ∧
          ε ^ 3 * (Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
                ∂gaussianPhaseMeasure))
            + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2
              ∂torusVolume) ≤
            C * ε ^ 2 := by
  obtain ⟨C₁, -, h₁⟩ := exists_integral_stationaryResidual_sq_le_div hn hb hb_per hb_div
  obtain ⟨C₂, -, h₂⟩ :=
    exists_sum_integral_positionPartial_stationaryResidual_sq_le_div_sq hn hb hb_per hb_div
  obtain ⟨C₃, -, h₃⟩ :=
    exists_sum_integral_maxwellianProjection_coord_mul_stationaryResidual_sq_le hn hb hb_per
      hb_div
  -- `K = √C₁ + √C₂ + √C₃` bounds the three rates, and `C_b = 3K`
  set K := Real.sqrt C₁ + Real.sqrt C₂ + Real.sqrt C₃
  have hK₁ : Real.sqrt C₁ ≤ K := by
    have := Real.sqrt_nonneg C₂
    have := Real.sqrt_nonneg C₃
    linarith
  have hK₂ : Real.sqrt C₂ ≤ K := by
    have := Real.sqrt_nonneg C₁
    have := Real.sqrt_nonneg C₃
    linarith
  have hK₃ : Real.sqrt C₃ ≤ K := by
    have := Real.sqrt_nonneg C₁
    have := Real.sqrt_nonneg C₂
    linarith
  have hK : 0 ≤ K := (Real.sqrt_nonneg C₁).trans hK₁
  refine ⟨3 * K, by positivity, fun ε hε hε1 u hu => ?_⟩
  set A := Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)
  set B := Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
    ∂gaussianPhaseMeasure)
  set D := Real.sqrt (∫ x, ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2
    ∂torusVolume) with hD_def
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
  -- `‖R‖_𝓗 ≤ K ε^{−1/2}`
  have hA : A ≤ K / Real.sqrt ε := by
    calc A ≤ Real.sqrt (C₁ / ε) := Real.sqrt_le_sqrt (h₁ ε hε hε1 u hu)
      _ = Real.sqrt C₁ / Real.sqrt ε := Real.sqrt_div' C₁ hε.le
      _ ≤ K / Real.sqrt ε := div_le_div_of_nonneg_right hK₁ hs.le
  -- `‖∇ₓR‖_𝓗 ≤ K ε⁻¹`
  have hB : B ≤ K / ε := by
    calc B ≤ Real.sqrt (C₂ / ε ^ 2) := Real.sqrt_le_sqrt (h₂ ε hε hε1 u hu)
      _ = Real.sqrt C₂ / ε := by rw [Real.sqrt_div' C₂ (sq_nonneg ε), Real.sqrt_sq hε.le]
      _ ≤ K / ε := div_le_div_of_nonneg_right hK₂ hε.le
  -- `‖∫ y R M dy‖_{L²} ≤ K`, through `|∫ y R M dy|² = Σᵢ Π(yᵢR)²`
  have hD : D ≤ K := by
    have hR : MemSM (stationaryResidual b u) := memSM_stationaryResidual hb hb_per hu.1 hu.2.1
    have hmom : ∫ x, ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2
        ∂torusVolume = ∑ i, ∫ x, maxwellianProjection
          (fun q => q.2 i * stationaryResidual b u q) x ^ 2 ∂torusVolume := by
      rw [funext hR.norm_integral_mul_maxwellian_smul_sq]
      exact integral_finsetSum _ fun i _ => integrable_torusVolume_of_continuous
        ((hR.coord_mul i).contDiff_maxwellianProjection.continuous.pow 2)
    calc D ≤ Real.sqrt C₃ := by
          rw [hD_def, hmom]
          exact Real.sqrt_le_sqrt (h₃ ε hε hε1 u hu)
      _ ≤ K := hK₃
  -- the source size
  have e₁ : ε ^ 3 * (K / Real.sqrt ε) = K * (ε ^ 2 * Real.sqrt ε) := by
    rw [show ε ^ 3 * (K / Real.sqrt ε) = K * ε ^ 2 * (ε / Real.sqrt ε) by ring, Real.div_sqrt]
    ring
  have e₂ : ε ^ 3 * (K / ε) = K * ε ^ 2 := by
    rw [mul_div_assoc', div_eq_iff hε.ne']
    ring
  have hA' : ε ^ 3 * A ≤ K * (ε ^ 2 * Real.sqrt ε) :=
    e₁ ▸ mul_le_mul_of_nonneg_left hA (by positivity)
  have hB' : ε ^ 3 * B ≤ K * ε ^ 2 := e₂ ▸ mul_le_mul_of_nonneg_left hB (by positivity)
  have hD' : ε ^ 2 * D ≤ ε ^ 2 * K := mul_le_mul_of_nonneg_left hD (by positivity)
  have hS : ε ^ 3 * (A + B) + ε ^ 2 * D ≤ K * (ε ^ 2 * Real.sqrt ε + ε ^ 2 + ε ^ 2) := by
    linear_combination hA' + hB' + hD'
  have hX : 0 ≤ K * (ε ^ 2 * Real.sqrt ε + ε ^ 2 + ε ^ 2) := by positivity
  have hY : 0 ≤ K * ε ^ 2 * (1 - Real.sqrt ε) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hs1)
  refine ⟨hA.trans (div_le_div_of_nonneg_right (by linarith) hs.le),
    hB.trans (div_le_div_of_nonneg_right (by linarith) hε.le), hD.trans (by linarith), ?_, ?_⟩
  · linear_combination hS + 2 * hX
  · linear_combination hS + hY

end StationaryKFP
