/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.ExistsUniqueIsCorrectedStationaryDensity

/-!
# Frozen statement: the existence and uniqueness of the corrected stationary density (§1.1)

Author-approved Lean statement of the existence and uniqueness of the corrected stationary density
(§1.1) of `main-ndim-projection.tex` (commit `1f1676f`, lines 220–241), frozen on 2026-11-10 as
manifest entry `stationary_approx_existsUnique_v1` of `frozen-manifest.json` under author rulings
R2, R4 (`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.ExistsUniqueIsCorrectedStationaryDensity` will prove the statement; sealing
changes only the proof body, to a one-line application of
`StationaryKFP.Provider.existsUnique_isCorrectedStationaryDensity`. A defect in the statement
requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Existence and uniqueness of `u^ε_∞`** (§1.1 after `eq:stationary-approx`: Krein–Rutman, the
strong maximum principle and elliptic regularity): for every `ε > 0` there is exactly one
normalized smooth stationary density of the corrected approximation. -/
theorem existsUnique_isCorrectedStationaryDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃! u, IsCorrectedStationaryDensity b ε u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.existsUnique_isCorrectedStationaryDensity n hn b hb hb_per hb_div ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
