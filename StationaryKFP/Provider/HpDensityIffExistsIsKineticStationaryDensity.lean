/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Kinetic.HPCorrespondence

/-!
# Provider: the Hairer–Pavliotis conclusion in the variables of the paper (Appendix A)

This module is the registered provider of the frozen anchor
`StationaryKFP.hpDensity_iff_exists_isKineticStationaryDensity`
(`StationaryKFP/Frozen/HpDensityIffExistsIsKineticStationaryDensity.lean`, manifest entry
`stationary_kfp_hp_iff_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.hpDensity_iff_exists_isKineticStationaryDensity`, from ordinary
implementation modules; the anchor was sealed on 2026-11-25 under ruling R7, by changing only its
proof body. The proof is one application of the library theorem
`StationaryKFP.hpDensity_iff_exists_gaussianWeighted` (`StationaryKFP.Kinetic.HPCorrespondence`),
whose statement is the frozen statement as a Lean expression, up to the names of the four binders
it does not use (`_hn`, `_hb`, `_hb_per`, `_hb_div`). The hypotheses `2 ≤ n`, the
smoothness and periodicity of `b` and `∇·b = 0` are passed to the library theorem, which does not
use them.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **The Hairer–Pavliotis conclusion in the paper's variables**, the registered provider of the
frozen anchor `stationary_kfp_hp_iff_v1`
(`StationaryKFP/Frozen/HpDensityIffExistsIsKineticStationaryDensity.lean`), with the frozen
statement as the same Lean expression. An application of
`StationaryKFP.hpDensity_iff_exists_gaussianWeighted`. -/
theorem hpDensity_iff_exists_isKineticStationaryDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) :
    (∃ ρHP : Vec n × Vec n → ℝ, ContDiff ℝ ∞ ρHP ∧ IsPeriodicInPosition ρHP ∧
      (∀ x ξ : Vec n,
        (Real.sqrt ε)⁻¹ * (-divergence (fun x' => ρHP (x', ξ) • ξ) x
            - divergence (fun ξ' => ρHP (x, ξ') • b x) ξ)
          + ε⁻¹ * (divergence (fun ξ' => ρHP (x, ξ') • ξ') ξ
            + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => ρHP (x, ξ')) ξ) = 0) ∧
      ∫ p, ρHP p ∂phaseVolume = 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 2 / Real.sqrt (2 * ε) ^ 2 → ∀ k N : ℕ, ∃ C : ℝ,
        ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
          ‖iteratedFDeriv ℝ k (fun q => Real.exp (δ * ‖q.2‖ ^ 2 / 2) * ρHP q) p‖ ≤ C) ↔
      ∃ ρ, IsKineticStationaryDensity b ε ρ ∧
        ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ k N : ℕ, ∃ C : ℝ,
          ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
            ‖iteratedFDeriv ℝ k (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) p‖ ≤ C :=
  hpDensity_iff_exists_gaussianWeighted hn b hb hb_per hb_div ε hε

end StationaryKFP.Provider
