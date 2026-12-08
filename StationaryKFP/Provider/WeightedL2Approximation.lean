/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.IntroWeightedL2

/-!
# Provider: Theorem `thm:intro-weighted-L2`

This module is the registered provider of the frozen anchor
`StationaryKFP.weighted_L2_approximation` (`StationaryKFP/Frozen/WeightedL2Approximation.lean`,
manifest entry `thm_intro_weighted_L2_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.weighted_L2_approximation`, from ordinary implementation modules; the anchor
was sealed on 2026-11-16 under ruling R7, by changing only its proof body. The frozen statement is
Theorem `thm:intro-weighted-L2` of `main-ndim-projection.tex` (commit `1f1676f`, l.285–306, proof
l.3727–3742).

The proof is one application of the library theorem `StationaryKFP.exists_weighted_L2_approximation`
(`StationaryKFP.Approximation.IntroWeightedL2`), whose statement is the frozen statement as a Lean
expression. That theorem consumes Theorem `thm:intro-structure` in the library
(`StationaryKFP.Approximation.IntroStructure`), never the frozen anchor of Theorem
`thm:intro-structure` or its provider, and the constant-`b` clause is `constant_flow_clause`
(`StationaryKFP.Kinetic.ConstantFlowUniqueness`).

The solution `u` of `eq:stationary-approx` enters only through `IsCorrectedStationaryDensity b ε u`
(ruling R6, the given-solution route); its smoothness and periodicity come from that frozen solution
class (`Defs`), and where the path needs its positivity, that is the proved
`IsCorrectedStationaryDensity.pos` (the Kato–Hopf route). The weight premise of the §5 chain (of
`exists_stationary_kinetic_stability`) is discharged in the library by the same hypothesis on `u`.
The density `ρ` enters through `IsKineticStationaryDensity b ε ρ` and `MemSM (centeredProfile b ρ)`,
the explicit premise of ruling R1, in place of `lem:stationary-kinetic-smoothness`. Nothing assumes
the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, the existence or
uniqueness of `u`, the Hairer–Pavliotis results or the uniqueness of `ρ`: every clause quantifies
over every such `ρ` and `u`, so Theorem `thm:intro-weighted-L2` needs no existence hypothesis.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Theorem `thm:intro-weighted-L2`**, the registered provider of the frozen anchor
`thm_intro_weighted_L2_v1` (`StationaryKFP/Frozen/WeightedL2Approximation.lean`;
`main-ndim-projection.tex`, commit `1f1676f`, l.285–306), with the frozen statement as the same Lean
expression. For a smooth divergence-free `b` on `𝕋ⁿ`, `n ≥ 2`, the normalized stationary kinetic
density is within `O(ε)` of `M_b u^ε_∞` in `L²(M_b⁻¹)`; the rate is sharp for non-constant `b`, and
the error vanishes identically for constant `b`. An application of
`StationaryKFP.exists_weighted_L2_approximation`. -/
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
  exists_weighted_L2_approximation hn b hb hb_per hb_div

end StationaryKFP.Provider
