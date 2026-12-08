/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.WeightedL2Approximation

/-!
# Frozen statement: Theorem `thm:intro-weighted-L2`

Author-approved Lean statement of Theorem `thm:intro-weighted-L2` of `main-ndim-projection.tex`
(commit `1f1676f`, lines 285–306), frozen on 2026-11-10 as manifest entry `thm_intro_weighted_L2_v1`
of `frozen-manifest.json` under author rulings R1, R2, R3 (`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.WeightedL2Approximation` will prove the statement; sealing changes only the
proof body, to a one-line application of `StationaryKFP.Provider.weighted_L2_approximation`. A
defect in the statement requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Theorem `thm:intro-weighted-L2`.** For a smooth divergence-free `b` on `𝕋ⁿ`, `n ≥ 2`, the
normalized stationary kinetic density is within `O(ε)` of `M_b u^ε_∞` in `L²(M_b⁻¹)`; the rate is
sharp for non-constant `b`, and the error vanishes identically for constant `b`. -/
theorem weighted_L2_approximation (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) ≤
          ENNReal.ofReal (C * ε)) ∧
      ((¬ ∃ b₀, ∀ x, b x = b₀) → ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u,
        IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
        IsCorrectedStationaryDensity b ε u →
        ENNReal.ofReal (c * ε) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1)) ∧
      ((∃ b₀, ∀ x, b x = b₀) → ∀ ε, 0 < ε → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        ρ = localMaxwellian b ∧ u = (fun _ => 1) ∧
          (fun p => ρ p - localMaxwellian b p * u p.1) = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.weighted_L2_approximation n hn b hb hb_per hb_div
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
