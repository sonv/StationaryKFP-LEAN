/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Kinetic.FluxDefectEstimate
import StationaryKFP.Kinetic.KineticStability
import StationaryKFP.Kinetic.MacroBounds
import StationaryKFP.Kinetic.MacroMicroBounds
import StationaryKFP.Macroscopic.StationaryExistence

/-!
# The §5 chain without the weight premise

With the existence of `u_ε`, this module proves nine stationary kinetic estimates of
`main-ndim-projection.tex` (commit `1f1676f`) without their weight premise
`∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →`:
- `exists_torusL2Norm_maxwellianProjection_add_le'` and
  `exists_sq_mul_integral_maxwellianProjection_sq_add_le'` (graph node
  `lem:basic-stationary-macro-micro#macro-bounds`, l.2299–2306, proof l.2345–2348, and its
  consumer form), from (D) and (D') of `StationaryKFP.Kinetic.MacroBounds`;
- `exists_basic_micro_by_flux'` (graph node `lem:basic-stationary-macro-micro#micro-closure`, its
  last conjunct, l.2308–2317 and l.2474–2483) and `exists_basic_stationary_macro_micro'` (graph
  node `lem:basic-stationary-macro-micro`, l.2295–2318), from
  `StationaryKFP.Kinetic.MacroMicroBounds`;
- `exists_xr_by_flux_source'` (graph node `lem:stationary-flux-defect-estimate#xr-by-flux`,
  l.2926–2946), `exists_stationary_flux_defect_absorption'` (graph node
  `lem:stationary-flux-defect-estimate#absorption`, l.2947–2969) and
  `exists_stationary_flux_defect_estimate'` (graph node `lem:stationary-flux-defect-estimate`,
  l.2811–2837), from `StationaryKFP.Kinetic.FluxDefectEstimate`;
- `exists_stationary_kinetic_stability_final_absorption'` (graph node
  `prop:stationary-kinetic-stability#final-absorption`, l.2972–2985) and
  `exists_stationary_kinetic_stability'` (graph node `prop:stationary-kinetic-stability`,
  l.2141–2167), from `StationaryKFP.Kinetic.KineticStability`.

The prime marks the form without the weight premise; the unprimed names are the conditional
theorems. Each target is the form of a conditional theorem without its weight premise, discharged
by the headline `exists_isCorrectedStationaryDensity` (`Macroscopic/StationaryExistence`) at the
same `ε`; the constants are those of the conditional theorem, chosen before `ε`. The source
statements of these nodes (l.2101–2108, l.2141–2167, l.2295–2318, l.2811–2837) do not mention
`u_ε`. Their proofs reach `sec:intro.stationary-densities#approx-positive` through
`lem:resolvent`, and that dependency is consumed through the headline.

The targets are stated for every `h ∈ 𝒮_M` and `R` (in `𝒮_M` too, except in (D) and (D'))
satisfying `eq:stationary-pair-hypotheses` (l.2101–2108), and none of them mentions `ρ`. Where
they are applied to the stationary kinetic density `ρ`, its regularity is the premise
`MemSM (centeredProfile b ρ)`: `MemSM (centeredProfile b ρ)` is the explicit premise of ruling R1,
in place of `lem:stationary-kinetic-smoothness`, and nothing here assumes the Hairer–Pavliotis
results or the uniqueness of `ρ`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- **The macroscopic bounds `eq:basic-macro-resolvent`** (graph node
`lem:basic-stationary-macro-micro#macro-bounds`, l.2299–2306, proof l.2345–2348): for `n ≥ 2`
there is `C_b > 0`, depending only on `n` and `b`, such that for every `ε > 0` and every `h ∈ 𝒮_M`
and `R` with `𝒯h − ε⁻¹Lh = −εR`, `∫∫ h M = 0` and `Π R = 0` (`eq:stationary-pair-hypotheses`,
l.2101–2108; `R ∈ 𝒮_M` is not needed), `‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ C_b ε⁻¹ ‖𝒟_ε‖_{L²}`, where
`q = Π h` and `𝒟_ε` is the flux defect of `eq:flux-defect`. From
`exists_torusL2Norm_maxwellianProjection_add_le` and the headline.
The prime marks this form without the weight premise. -/
theorem exists_torusL2Norm_maxwellianProjection_add_le' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ h R : Vec n × Vec n → ℝ, MemSM h →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        torusL2Norm (maxwellianProjection h) + torusL2Norm (∇ (maxwellianProjection h)) ≤
          ENNReal.ofReal (C / ε) * torusL2Norm (fluxDefect b ε h) := by
  obtain ⟨C, hC, h⟩ := exists_torusL2Norm_maxwellianProjection_add_le hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε u hu

/-- **The macroscopic bounds, squared and in real integrals (D')** (graph node
`lem:basic-stationary-macro-micro#macro-bounds`, its consumer form): for `n ≥ 2` there is
`C_b > 0`, depending only on `n` and `b`, such that for every `ε > 0` and every pair as in the
previous target, `ε² (‖q‖²_{L²} + ‖∇ₓq‖²_{L²}) ≤ C_b ‖𝒟_ε‖²_{L²}`. From
`exists_sq_mul_integral_maxwellianProjection_sq_add_le` and the headline.
The prime marks this form without the weight premise. -/
theorem exists_sq_mul_integral_maxwellianProjection_sq_add_le' (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ h R : Vec n × Vec n → ℝ, MemSM h →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        ε ^ 2 * (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
            + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
          C * ∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume := by
  obtain ⟨C, hC, h⟩ := exists_sq_mul_integral_maxwellianProjection_sq_add_le hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε u hu

/-- **The microscopic bound through the flux defect `eq:basic-micro-by-flux`** (graph node
`lem:basic-stationary-macro-micro#micro-closure`, its last conjunct; l.2308–2317, Step 5
l.2474–2483; the first three conjuncts are
`exists_sqrt_integral_norm_gradient_sub_maxwellianProjection_sq_le`, which has no weight
premise): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`,
such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`,
`‖∇_y r‖_𝓗 + ‖r‖_𝓗 ≤ C_b ‖𝒟_ε‖_{L²} + C_b ε² ‖R‖_𝓗`. From `exists_basic_micro_by_flux` and
the headline. The prime marks this form without the weight premise. -/
theorem exists_basic_micro_by_flux' (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
            ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
          C * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
            + C * ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨C, εb, hC, hεb, hεb1, h⟩ := exists_basic_micro_by_flux hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

/-- **Macroscopic and microscopic error bounds through the flux defect** (graph node
`lem:basic-stationary-macro-micro`, l.2295–2318, proof l.2320–2484): for `n ≥ 2` there are
`C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b` and all
`h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`, with `q = Π h`, `r = (I − Π) h` and
the flux defect `𝒟_ε`: `‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ C_b ε⁻¹ ‖𝒟_ε‖_{L²}` and
`‖∇_y r‖_𝓗 + ‖r‖_𝓗 ≤ C_b ‖𝒟_ε‖_{L²} + C_b ε² ‖R‖_𝓗`. From
`exists_basic_stationary_macro_micro` and the headline.
The prime marks this form without the weight premise. -/
theorem exists_basic_stationary_macro_micro' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)
            + Real.sqrt (∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
          C / ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ∧
        Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
            ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
          C * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
            + C * ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨C, εb, hC, hεb, hεb1, h⟩ := exists_basic_stationary_macro_micro hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

/-- **`∇ₓr` controlled by the flux defect and the source `eq:xr-by-flux-source`** (graph node
`lem:stationary-flux-defect-estimate#xr-by-flux`; Step 3 of the proof of
`lem:stationary-flux-defect-estimate`, l.2926–2946): for `n ≥ 2` there are `C_b > 0` and
`ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M`
satisfying `eq:stationary-pair-hypotheses`, with `q = Π h` and `r = (I − Π) h`:
`‖h‖²_𝓗 = ‖q‖²_{L²} + ‖r‖²_𝓗`, and
`‖∇ₓr‖_𝓗 ≤ C_b ε^{−1/2} ‖𝒟_ε‖_{L²} + C_b ε^{5/2} ‖R‖_𝓗 + C_b ε² ‖∇ₓR‖_𝓗`. From
`exists_xr_by_flux_source` and the headline.
The prime marks this form without the weight premise. -/
theorem exists_xr_by_flux_source' (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        ∫ p, h p ^ 2 ∂gaussianPhaseMeasure =
            ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure ∧
          Real.sqrt (∑ k, ∫ p, positionPartial k
              (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2 ∂gaussianPhaseMeasure) ≤
            C / Real.sqrt ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
              + C * ε ^ 2 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure) := by
  obtain ⟨C, εb, hC, hεb, hεb1, h⟩ := exists_xr_by_flux_source hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

/-- **The `ε_b` choice closing the flux-defect loop** (graph node
`lem:stationary-flux-defect-estimate#absorption`; l.2947–2969): for `n ≥ 2` there are `C_b > 0`
and `ε_b ∈ (0, 1]` with `C_b ε_b^{1/2} ≤ 1/2`, depending only on `n` and `b`, such that for
`0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`: the substituted
inequality `‖𝒟_ε‖_{L²} ≤ C_b ε^{1/2} ‖𝒟_ε‖_{L²} + C_b ε ‖r‖_𝓗 + C_b ε^{7/2} ‖R‖_𝓗 +
C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R` and the absorbed bound with the constant `2 C_b`, where
`𝓜_R = ‖∫ y R M dy‖_{L²}`. From `exists_stationary_flux_defect_absorption` and the
headline. The prime marks this form without the weight premise. -/
theorem exists_stationary_flux_defect_absorption' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ C * Real.sqrt εb ≤ 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * Real.sqrt ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
              + C * ε * Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume) ∧
          Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            2 * (C * ε * Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) := by
  obtain ⟨C, εb, hC, hεb, hεb1, hCε, h⟩ :=
    exists_stationary_flux_defect_absorption hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, hCε, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

/-- **The flux defect bounded by the microscopic part and the source
`eq:stationary-flux-defect-estimate`** (graph node `lem:stationary-flux-defect-estimate`,
l.2811–2837, proof l.2839–2970): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending
only on `n` and `b`, such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` satisfying
`eq:stationary-pair-hypotheses`, with `r = (I − Π) h`, the flux defect `𝒟_ε` and
`𝓜_R = ‖∫ y R M dy‖_{L²}`,
`‖𝒟_ε‖_{L²} ≤ C_b ε ‖r‖_𝓗 + C_b ε^{7/2} ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R`. From
`exists_stationary_flux_defect_estimate` and the headline.
The prime marks this form without the weight premise. -/
theorem exists_stationary_flux_defect_estimate' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
          C * ε * Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 3 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                ∂torusVolume) := by
  obtain ⟨C, εb, hC, hεb, hεb1, h⟩ := exists_stationary_flux_defect_estimate hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

/-- **The final absorption** (graph node `prop:stationary-kinetic-stability#final-absorption`,
proof l.2972–2985): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]` with `C_b ε_b ≤ 1/2`,
depending only on `n` and `b`, such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` satisfying
`eq:stationary-pair-hypotheses`: `‖𝒟_ε‖ ≤ C_b ε ‖𝒟_ε‖ + C_b (ε³ + ε^{7/2}) ‖R‖_𝓗 +
C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R` (l.2973–2982), `ε^{7/2} ≤ ε³` (l.2983), and
`‖𝒟_ε‖ ≤ 4 C_b 𝔖_ε[R]` (l.2984–2985). From
`exists_stationary_kinetic_stability_final_absorption` and the headline.
The prime marks this form without the weight premise. -/
theorem exists_stationary_kinetic_stability_final_absorption' (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ C * εb ≤ 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
              + C * (ε ^ 3 + ε ^ 3 * Real.sqrt ε)
                * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume) ∧
          ε ^ 3 * Real.sqrt ε ≤ ε ^ 3 ∧
          Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            4 * C * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) := by
  obtain ⟨C, εb, hC, hεb, hεb1, hCε, h⟩ :=
    exists_stationary_kinetic_stability_final_absorption hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, hCε, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

/-- **Stationary kinetic stability through the flux defect** (graph node
`prop:stationary-kinetic-stability`, l.2141–2167, proof l.2972–2989): for `n ≥ 2` there are
`C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b` and all
`h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`, with
`𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}` (`eq:stationary-source-size`):
`‖𝒟_ε‖_{L²} ≤ C_b 𝔖_ε[R]`, `‖q‖_{H¹} ≤ C_b ε⁻¹ 𝔖_ε[R]` and
`‖r‖_𝓗 + ‖∇_y r‖_𝓗 ≤ C_b (𝔖_ε[R] + ε² ‖R‖_𝓗)`. From `exists_stationary_kinetic_stability`
and the headline. The prime marks this form without the weight premise. -/
theorem exists_stationary_kinetic_stability' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) ∧
          Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
            C / ε * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) ∧
          Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                  ∂gaussianPhaseMeasure) ≤
            C * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)
              + ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)) := by
  obtain ⟨C, εb, hC, hεb, hεb1, h⟩ := exists_stationary_kinetic_stability hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, fun ε hε hεle => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε hεle u hu

end StationaryKFP
