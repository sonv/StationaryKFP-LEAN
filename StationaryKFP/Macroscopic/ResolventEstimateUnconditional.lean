/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Macroscopic.ResolventEstimate
import StationaryKFP.Macroscopic.StationaryExistence

/-!
# The resolvent estimate without the weight premise

A macroscopic consequence of the existence of `u_ε`. This module proves the three resolvent
estimates of `StationaryKFP.Macroscopic.ResolventEstimate` for `lem:resolvent` of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.1988–1997, proof l.2002–2078), for
smooth `w`, without their weight premise `∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →`:
- `exists_resolvent_gradient_estimate'` (graph node `lem:resolvent#gradient`, l.2060–2078), from
  `exists_resolvent_gradient_estimate`;
- `exists_h1Norm_le_mul_hMinusOneNorm'` (graph node `lem:resolvent`, conclusion (i), node form,
  l.1988–1997), from `exists_h1Norm_le_mul_hMinusOneNorm`;
- `exists_resolvent_estimate_of_eq_neg_divergence'` (graph node `lem:resolvent`, its divergence
  form for `lem:basic-stationary-macro-micro#macro-bounds`, l.2345–2348), from
  `exists_resolvent_estimate_of_eq_neg_divergence`.

The prime marks the form without the weight premise; the unprimed names are the conditional
theorems (`StationaryKFP.Macroscopic.ResolventEstimate`). These forms are for smooth `w`; the `H¹`
forms of the first two are in `StationaryKFP.Macroscopic.ResolventEstimateH1`.

Each target is the form of a conditional theorem without its weight premise, discharged by
`exists_isCorrectedStationaryDensity` (`StationaryKFP.Macroscopic.StationaryExistence`) at the
same `ε`; the constants are those of the conditional theorem, chosen before `ε`. The source
statements of these nodes do not mention `u_ε`. Their proofs reach
`sec:intro.stationary-densities#approx-positive` through `lem:resolvent`, whose proof writes
`w = u_ε θ` (l.2012–2016), and that dependency is consumed through the existence theorem. This
module imports no Kinetic module.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- **Gradient recovery, the core form (A), without the weight premise** (graph node
`lem:resolvent#gradient`, l.2060–2078, smooth `w`): for `n ≥ 2` there are `A_b, C_2 ≥ 0`,
depending only on `n` and `b`, such that for every `ε > 0`, every smooth periodic `w` with
`∫ w = 0` and every `S` that bounds the pairings `|∫ θ 𝓛_ε w| ≤ S ‖θ‖_{H¹}` with all smooth
periodic `θ`, writing `s = S/ε`: `‖w‖²_{H¹} ≤ A_b ‖w‖²_{L²} + s ‖w‖_{H¹} ≤ A_b C_2² s² +
½ ‖w‖²_{H¹} + ½ s²`, hence `‖w‖_{H¹} ≤ C_R s` with `C_R = (2 A_b C_2² + 1)^{1/2}` (l.2078).
From `exists_resolvent_gradient_estimate` and `exists_isCorrectedStationaryDensity`.
The prime marks this form without the weight premise. -/
theorem exists_resolvent_gradient_estimate' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ A C₂ : ℝ, 0 ≤ A ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w → ∫ x, w x ∂torusVolume = 0 →
      ∀ S : ℝ, (∀ θ : Vec n → ℝ, ContDiff ℝ ∞ θ → IsPeriodic θ →
          |∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
            S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume)) →
        ∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume ≤
            A * ∫ x, w x ^ 2 ∂torusVolume
              + S / ε * Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ∧
          A * ∫ x, w x ^ 2 ∂torusVolume
              + S / ε * Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ≤
            A * C₂ ^ 2 * (S / ε) ^ 2
              + (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) / 2
              + (S / ε) ^ 2 / 2 ∧
          Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ≤
            Real.sqrt (2 * A * C₂ ^ 2 + 1) / ε * S := by
  obtain ⟨A, C₂, hA, hC₂, h⟩ := exists_resolvent_gradient_estimate hn hb hb_per hb_div
  refine ⟨A, C₂, hA, hC₂, fun ε hε => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε u hu

/-- **The resolvent estimate `eq:limit-H1-resolvent`, node form (B), without the weight
premise** (graph node `lem:resolvent`, conclusion (i), l.1988–1997, proof l.2002–2078, smooth
`w`): for `n ≥ 2` there is `C_R > 0`, depending only on `n` and `b`, such that for every `ε > 0`
and every smooth periodic `w` with `∫ w = 0`, `‖w‖_{H¹} ≤ (C_R/ε) ‖𝓛_ε w‖_{H⁻¹}`, with the weak
operators of `eq:weak-operators`. From `exists_h1Norm_le_mul_hMinusOneNorm` and
`exists_isCorrectedStationaryDensity`. The prime marks this form without the weight premise. -/
theorem exists_h1Norm_le_mul_hMinusOneNorm' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w → ∫ x, w x ∂torusVolume = 0 →
        h1Norm w (∇ w) ≤ ENNReal.ofReal (C / ε) *
          hMinusOneNorm
            (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w (∇ w) φ Dφ) := by
  obtain ⟨C, hC, h⟩ := exists_h1Norm_le_mul_hMinusOneNorm hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε u hu

/-- **The resolvent estimate in divergence form (C), without the weight premise** (graph node
`lem:resolvent`, its consumer form for `lem:basic-stationary-macro-micro#macro-bounds`,
l.2345–2348): for `n ≥ 2` there is `C_R > 0`, depending only on `n` and `b`, such that for every
`ε > 0`, every smooth periodic `w` with `∫ w = 0` and every `C¹` periodic field `D` with
`𝓛_ε w = −∇ₓ·D`, `‖w‖_{H¹} ≤ (C_R/ε) ‖D‖_{L²}`. From
`exists_resolvent_estimate_of_eq_neg_divergence` and `exists_isCorrectedStationaryDensity`.
The prime marks this form without the weight premise. -/
theorem exists_resolvent_estimate_of_eq_neg_divergence' (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ (w : Vec n → ℝ) (D : Vec n → Vec n), ContDiff ℝ ∞ w → IsPeriodic w →
        ∫ x, w x ∂torusVolume = 0 → ContDiff ℝ 1 D → IsPeriodic D →
        (∀ x, stationaryCorrectedOperator b ε w x = -divergence D x) →
        Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ≤
          C / ε * Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂torusVolume) := by
  obtain ⟨C, hC, h⟩ := exists_resolvent_estimate_of_eq_neg_divergence hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨u, hu⟩ := exists_isCorrectedStationaryDensity hb hb_per hε
  exact h ε hε u hu

end StationaryKFP
