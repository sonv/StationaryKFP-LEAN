/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.IntroStructure
import StationaryKFP.Macroscopic.StationaryExistence

/-!
# Theorem 1.2 without the existence hypothesis

This module uses the existence of `u_ε` to prove
`exists_projection_structure`, the library form of the root `thm:intro-structure` of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.367–396, proof l.3665–3725), whose type
is the frozen statement of `thm_intro_structure_v1`: (a) the flux of `ρ^ε_∞` is the corrected flux
`F m − ε∇m` of its marginal `m` up to `O(ε²)` in `L²`, and `‖m − u^ε_∞‖_{H¹} = O(ε)`; (b) the
microscopic part `ρ^ε_∞ − M_b m` is `O(ε)` in `L²(M_b⁻¹)`, of exact order `ε` when `b` is not
constant.

The target is the form of a theorem without its existence hypothesis: the conditional theorem
`projection_structure_of_exists` (`StationaryKFP.Approximation.IntroStructure`), whose hypothesis
`hex`, that `eq:stationary-approx` has a normalized smooth solution for every `0 < ε ≤ 1`, is
discharged by the existence theorem `exists_isCorrectedStationaryDensity`
(`StationaryKFP.Macroscopic.StationaryExistence`) at the same `ε`. The hypothesis is used only for
the lower half of part (b), which quantifies over `ρ` alone; in part (a) and the upper half of
part (b), `u` enters only through the premise `IsCorrectedStationaryDensity b ε u`. The module is
an Approximation module because `IntroStructure` imports Kinetic modules.

The density `ρ` enters only through `IsKineticStationaryDensity b ε ρ` and
`MemSM (centeredProfile b ρ)`. `MemSM (centeredProfile b ρ)` is the explicit premise of ruling R1,
in place of `lem:stationary-kinetic-smoothness`, and nothing here assumes the Hairer–Pavliotis
results or the uniqueness of `ρ`.
-/

public section

open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- **Theorem `thm:intro-structure`** (library form of the root, l.367–396, proof l.3665–3725),
with the frozen statement of `thm_intro_structure_v1` and no existence hypothesis:
`projection_structure_of_exists` with `hex` discharged by `exists_isCorrectedStationaryDensity`.
(a) The flux of `ρ^ε_∞` is the corrected flux `F m − ε∇m` of its marginal up to `O(ε²)` in `L²`,
and `‖m − u^ε_∞‖_{H¹} = O(ε)`. (b) The microscopic part `ρ^ε_∞ − M_b m` is `O(ε)` in
`L²(M_b⁻¹)`, of exact order `ε` when `b` is non-constant. The registered provider is one
application of this theorem. -/
theorem exists_projection_structure (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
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
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1)) := by
  exact projection_structure_of_exists hn b hb hb_per hb_div fun ε hε _ =>
    exists_isCorrectedStationaryDensity hb hb_per hε

end StationaryKFP
