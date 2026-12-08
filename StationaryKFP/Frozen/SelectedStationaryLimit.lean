/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.SelectedStationaryLimit

/-!
# Frozen statement: Theorem `thm:selected-stationary-limit`

Author-approved Lean statement of Theorem `thm:selected-stationary-limit` of
`main-ndim-projection.tex` (commit `1f1676f`, lines 464–490), frozen on 2026-11-10 as manifest entry
`thm_selected_stationary_limit_v1` of `frozen-manifest.json` under author rulings R2, R3
(`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.SelectedStationaryLimit` will prove the statement; sealing changes only the
proof body, to a one-line application of `StationaryKFP.Provider.selected_stationary_limit`. A
defect in the statement requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Theorem `thm:selected-stationary-limit`.** Exactly one `u₀ ∈ 𝓘_b` (up to null sets) solves
the normalized variational problem; it is bounded above and away from zero, the corrected
stationary densities converge to it strongly in `H¹(𝕋ⁿ)` as `ε → 0`, and `u₀ ≡ 1` exactly when
`κ_b = ∇·c` is orthogonal to every first integral. -/
theorem selected_stationary_limit (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ u₀ : Vec n → ℝ, ∃ Du₀ : Vec n → Vec n, IsSelectedLimit b u₀ Du₀ ∧
      (∀ w Dw, IsSelectedLimit b w Dw → w =ᵐ[volume] u₀) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᵐ x, c ≤ u₀ x ∧ u₀ x ≤ C) ∧
      (∀ u : ℝ → Vec n → ℝ, (∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) →
        Tendsto (fun ε => h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x))
          (𝓝[>] 0) (𝓝 0)) ∧
      ((u₀ =ᵐ[volume] fun _ => 1) ↔
        ∀ φ Dφ, IsFirstIntegral b φ Dφ →
          ∫ x, φ x * divergence (acceleration b) x ∂torusVolume = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.selected_stationary_limit n hn b hb hb_per hb_div
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
