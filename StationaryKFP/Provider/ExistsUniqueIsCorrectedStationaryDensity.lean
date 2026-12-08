/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.StationaryExistence

/-!
# Provider: the existence and uniqueness of the corrected stationary density (§1.1)

This module is the registered provider of the frozen anchor
`StationaryKFP.existsUnique_isCorrectedStationaryDensity`
(`StationaryKFP/Frozen/ExistsUniqueIsCorrectedStationaryDensity.lean`, manifest entry
`stationary_approx_existsUnique_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.existsUnique_isCorrectedStationaryDensity`, from ordinary implementation
modules; the anchor was sealed on 2026-11-17 under ruling R7, by changing only its proof body. The
frozen statement is the existence and uniqueness of the normalized solution `u^ε_∞` of
`eq:stationary-approx`, in §1.1 of `main-ndim-projection.tex` (commit `1f1676f`, l.219–241), under
rulings R2 and R4.

The proof is one application of the library theorem
`StationaryKFP.IsCorrectedStationaryDensity.existsUnique`
(`StationaryKFP.Macroscopic.StationaryExistence`), whose statement is the frozen statement as a Lean
expression. Existence is the headline `exists_isCorrectedStationaryDensity`: a Galerkin scheme in
Fourier coefficients constructs a nonzero smooth periodic solution (the Lean-only route "Fredholm or
Galerkin existence for the `u` companion" of ruling R6), and the Kato–Hopf route
(`pos_of_stationaryCorrectedOperator_eq_zero`, by Kato's bound, the nodal lemma and the Hopf lemma)
gives it a sign, so that it can be normalized. Uniqueness among all normalized smooth solutions,
signed ones included (ruling R2), is `IsCorrectedStationaryDensity.unique`, by the weighted
Dirichlet identity. Smoothness and periodicity are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`). Nothing assumes the Krein–Rutman theorem, the strong
maximum principle or elliptic regularity, which the source cites at l.232–237. The hypotheses
`2 ≤ n` and `∇·b = 0` are passed to the library theorem, which does not use them.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Existence and uniqueness of `u^ε_∞`**, the registered provider of the frozen anchor
`stationary_approx_existsUnique_v1`
(`StationaryKFP/Frozen/ExistsUniqueIsCorrectedStationaryDensity.lean`; `main-ndim-projection.tex`,
commit `1f1676f`, l.219–241), with the frozen statement as the same Lean expression: for every
`ε > 0` there is exactly one normalized smooth stationary density of the corrected approximation.
An application of `StationaryKFP.IsCorrectedStationaryDensity.existsUnique`. -/
theorem existsUnique_isCorrectedStationaryDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) :
    ∃! u, IsCorrectedStationaryDensity b ε u :=
  IsCorrectedStationaryDensity.existsUnique hn b hb hb_per hb_div ε hε

end StationaryKFP.Provider
