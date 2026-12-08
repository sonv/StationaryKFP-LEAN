/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.Positivity

/-!
# Provider: the positivity of the corrected stationary density (§1.1)

This module is the registered provider of the frozen anchor
`StationaryKFP.pos_of_isCorrectedStationaryDensity`
(`StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean`, manifest entry
`stationary_approx_positive_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.pos_of_isCorrectedStationaryDensity`, from ordinary implementation modules;
the anchor was sealed on 2026-11-12 under ruling R7, by changing only its proof body. The frozen
statement is the positivity of the normalized solution of `eq:stationary-approx` asserted in §1.1 of
`main-ndim-projection.tex` (commit `1f1676f`, l.235–236). The statement is proved by the Kato–Hopf
route, approved by ruling R6: Kato's bound, the nodal lemma and the Hopf lemma, assembled in
`StationaryKFP.Macroscopic.Positivity` as `StationaryKFP.IsCorrectedStationaryDensity.pos`, in place
of the Krein–Rutman theorem and the strong maximum principle that the source cites at l.232–237. The
hypotheses `2 ≤ n` and `∇·b = 0` of the frozen statement are not needed.


The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Positivity of `u^ε_∞`**, the registered provider of the frozen anchor
`stationary_approx_positive_v1` (`StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean`;
§1.1 of `main-ndim-projection.tex`, commit `1f1676f`, l.219–241: "a unique normalized positive
solution", l.235–236), with the frozen statement as the same Lean expression: for every `ε > 0`,
every normalized smooth stationary density of the corrected approximation is positive at every
point. It is an application of `StationaryKFP.IsCorrectedStationaryDensity.pos`, the
positivity theorem of the Kato–Hopf route; the hypotheses `2 ≤ n` and `∇·b = 0` are not
used. -/
theorem pos_of_isCorrectedStationaryDensity (_hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (_hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) (u : Vec n → ℝ) (hu : IsCorrectedStationaryDensity b ε u) (x : Vec n) :
    0 < u x :=
  hu.pos hb hb_per hε x

end StationaryKFP.Provider
