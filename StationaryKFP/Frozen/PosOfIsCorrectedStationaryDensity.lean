/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.PosOfIsCorrectedStationaryDensity

/-!
# Frozen statement: the positivity of the corrected stationary density (§1.1)

Author-approved Lean statement of the positivity of the corrected stationary density (§1.1) of
`main-ndim-projection.tex` (commit `1f1676f`, lines 219–241), frozen on 2026-11-11 as manifest
entry `stationary_approx_positive_v1` of `frozen-manifest.json` under author rulings R2, R4 and
R5 (`AUTHOR_RULINGS.md`).

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.PosOfIsCorrectedStationaryDensity` will prove the statement; sealing
changes only the proof body, to a one-line application of
`StationaryKFP.Provider.pos_of_isCorrectedStationaryDensity`. A defect in the statement
requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Positivity of `u^ε_∞`** (§1.1 after `eq:stationary-approx`: "a unique normalized positive
solution", by Krein–Rutman and the strong maximum principle): for every `ε > 0`, every normalized
smooth stationary density of the corrected approximation is positive at every point. With the
companion `existsUnique_isCorrectedStationaryDensity` this is the unique normalized positive
solution of the source. -/
theorem pos_of_isCorrectedStationaryDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) (u : Vec n → ℝ) (hu : IsCorrectedStationaryDensity b ε u) (x : Vec n) :
    0 < u x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.pos_of_isCorrectedStationaryDensity n hn b hb hb_per hb_div ε hε u hu x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
