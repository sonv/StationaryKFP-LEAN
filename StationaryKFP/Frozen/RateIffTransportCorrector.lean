/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.RateIffTransportCorrector

/-!
# Frozen statement: Theorem `thm:intro-rate`

Author-approved Lean statement of Theorem `thm:intro-rate` of `main-ndim-projection.tex` (commit
`1f1676f`, lines 561–577), frozen on 2026-11-10 as manifest entry `thm_intro_rate_v1` of
`frozen-manifest.json` under author rulings R1, R2, R3 (`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.RateIffTransportCorrector` will prove the statement; sealing changes only
the proof body, to a one-line application of `StationaryKFP.Provider.rate_iff_transport_corrector`.
A defect in the statement requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Theorem `thm:intro-rate`.** With `u₀` the selected limit, `‖u^ε_∞ − u₀‖_{H¹} = O(ε)` if and
only if the transport corrector equation `b·∇χ = Gu₀` has a solution `χ ∈ H¹(𝕋ⁿ)` in `H⁻¹`.
Under this condition `‖ρ^ε_∞ − M_b u₀‖_{L²(M_b⁻¹)} = O(ε)`, and this rate is sharp whenever `b` is
non-constant. -/
theorem rate_iff_transport_corrector (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    (u₀ : Vec n → ℝ) (Du₀ : Vec n → Vec n) (hu₀ : IsSelectedLimit b u₀ Du₀)
    (u : ℝ → Vec n → ℝ) (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    ((∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
        h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ≤ ENNReal.ofReal (C * ε)) ↔
      ∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b u₀ Du₀ χ) ∧
    ((∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b u₀ Du₀ χ) →
      ∀ ρ : ℝ → Vec n × Vec n → ℝ,
        (∀ ε, 0 < ε → IsKineticStationaryDensity b ε (ρ ε) ∧ MemSM (centeredProfile b (ρ ε))) →
        (∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
          weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1) ≤
            ENNReal.ofReal (C * ε)) ∧
        ((¬ ∃ b₀, ∀ x, b x = b₀) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] 0,
          ENNReal.ofReal (c * ε) ≤
            weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.rate_iff_transport_corrector n hn b hb hb_per hb_div u₀ Du₀ hu₀ u hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
