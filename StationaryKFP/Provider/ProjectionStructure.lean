/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.IntroStructureUnconditional

/-!
# Provider: Theorem `thm:intro-structure`

This module is the registered provider of the frozen anchor `StationaryKFP.projection_structure`
(`StationaryKFP/Frozen/ProjectionStructure.lean`, manifest entry `thm_intro_structure_v1`). It
proves the exact frozen statement as `StationaryKFP.Provider.projection_structure`, from ordinary
implementation modules; the anchor was sealed on 2026-11-17 under ruling R7, by changing only its
proof body. The frozen statement is Theorem `thm:intro-structure` of `main-ndim-projection.tex`
(commit `1f1676f`, l.367–396, proof l.3665–3725), under rulings R1, R2 and R3.

The proof is one application of the library theorem `StationaryKFP.exists_projection_structure`
(`StationaryKFP.Approximation.IntroStructureUnconditional`), whose statement is the frozen statement
as a Lean expression. That theorem is `projection_structure_of_exists`
(`StationaryKFP.Approximation.IntroStructure`) with its existence hypothesis discharged by the
headline `exists_isCorrectedStationaryDensity` (the Galerkin route of ruling R6, with the Kato–Hopf
route for the sign). It uses no frozen anchor and no provider.

In part (a) and the upper half of part (b), the solution `u` of `eq:stationary-approx` enters only
through `IsCorrectedStationaryDensity b ε u` (ruling R6, the given-solution route). The lower half
of part (b) quantifies over `ρ` alone, and there the headline supplies a solution at the same `ε`.
The smoothness and periodicity of `u` come from the frozen solution class (`Defs`), and where the
path needs its positivity, that is the proved `IsCorrectedStationaryDensity.pos` (the Kato–Hopf
route). The density `ρ` enters only through `IsKineticStationaryDensity b ε ρ` and
`MemSM (centeredProfile b ρ)`, the explicit premise of ruling R1, in place of
`lem:stationary-kinetic-smoothness`. Nothing assumes the Krein–Rutman theorem, the strong maximum
principle, elliptic regularity, the Hairer–Pavliotis results or the uniqueness of `ρ`.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Theorem `thm:intro-structure`**, the registered provider of the frozen anchor
`thm_intro_structure_v1` (`StationaryKFP/Frozen/ProjectionStructure.lean`;
`main-ndim-projection.tex`, commit `1f1676f`, l.367–396), with the frozen statement as the same Lean
expression. (a) The flux of `ρ^ε_∞` is the corrected flux `F m − ε∇m` of its marginal up to
`O(ε²)` in `L²`, and `‖m − u^ε_∞‖_{H¹} = O(ε)`. (b) The microscopic part `ρ^ε_∞ − M_b m` is
`O(ε)` in `L²(M_b⁻¹)`, of exact order `ε` when `b` is non-constant. An application of
`StationaryKFP.exists_projection_structure`. -/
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
  exists_projection_structure hn b hb hb_per hb_div

end StationaryKFP.Provider
