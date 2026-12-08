/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.ProjectionStructure

/-!
# Frozen statement: Theorem `thm:intro-structure`

Author-approved Lean statement of Theorem `thm:intro-structure` of `main-ndim-projection.tex`
(commit `1f1676f`, lines 367–396), frozen on 2026-11-10 as manifest entry `thm_intro_structure_v1`
of `frozen-manifest.json` under author rulings R1, R2, R3 (`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.ProjectionStructure` will prove the statement; sealing changes only the
proof body, to a one-line application of `StationaryKFP.Provider.projection_structure`. A defect in
the statement requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Theorem `thm:intro-structure`.** (a) The flux of `ρ^ε_∞` is the corrected flux
`F m − ε∇m` of its marginal up to `O(ε²)` in `L²`, and `‖m − u^ε_∞‖_{H¹} = O(ε)`.
(b) The microscopic part `ρ^ε_∞ − M_b m` is `O(ε)` in `L²(M_b⁻¹)`, of exact order `ε` when `b`
is non-constant. -/
theorem projection_structure (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        torusL2Norm (fun x => flux ρ x -
            (marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x)) ≤
          ENNReal.ofReal (C * ε ^ 2) ∧
        h1Norm (fun x => marginal ρ x - u x) (∇ fun x => marginal ρ x - u x) ≤
          ENNReal.ofReal (C * ε) ∧
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ≤
          ENNReal.ofReal (C * ε)) ∧
      ((¬ ∃ b₀, ∀ x, b x = b₀) → ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ,
        IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
        ENNReal.ofReal (c * ε) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.projection_structure n hn b hb hb_per hb_div
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
