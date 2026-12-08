/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Kinetic.HPConditional

/-!
# Provider: the stationary kinetic density from the Hairer–Pavliotis theorem (Appendix A)

This module is the registered provider of the frozen anchor
`StationaryKFP.exists_isKineticStationaryDensity_of_hpDensity`
(`StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean`, manifest entry
`stationary_kfp_existence_of_hp_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.exists_isKineticStationaryDensity_of_hpDensity`, from ordinary
implementation modules; the anchor was sealed on 2026-11-25 under ruling R7, by changing only its
proof body. The proof is one application of the library theorem
`StationaryKFP.exists_isKineticStationaryDensity_memSM_of_hpDensity`
(`StationaryKFP.Kinetic.HPConditional`), whose statement is the frozen statement as a Lean
expression. That theorem applies the forward direction of the converse lemma's library form
(`StationaryKFP.hpDensity_iff_exists_gaussianWeighted`, `StationaryKFP.Kinetic.HPCorrespondence`)
and then the `𝒮_M` derivation of Appendix `app:weighted-smoothness`
(`StationaryKFP.Kinetic.CenteredProfileSM`) at `ν = 3/4`. The hypotheses `2 ≤ n` and `∇·b = 0`
are passed to the converse lemma's library form, which does not use them; the smoothness and
periodicity of `b` enter the `𝒮_M` derivation.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Existence of a normalized stationary kinetic density in the class `𝒮_M`, from the
Hairer–Pavliotis theorem**, the registered provider of the frozen anchor
`stationary_kfp_existence_of_hp_v1`
(`StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean`), with the frozen
statement as the same Lean expression. An application of
`StationaryKFP.exists_isKineticStationaryDensity_memSM_of_hpDensity`. -/
theorem exists_isKineticStationaryDensity_of_hpDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε)
    (hHP : ∃ ρHP : Vec n × Vec n → ℝ, ContDiff ℝ ∞ ρHP ∧ IsPeriodicInPosition ρHP ∧
      (∀ x ξ : Vec n,
        (Real.sqrt ε)⁻¹ * (-divergence (fun x' => ρHP (x', ξ) • ξ) x
            - divergence (fun ξ' => ρHP (x, ξ') • b x) ξ)
          + ε⁻¹ * (divergence (fun ξ' => ρHP (x, ξ') • ξ') ξ
            + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => ρHP (x, ξ')) ξ) = 0) ∧
      ∫ p, ρHP p ∂phaseVolume = 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 2 / Real.sqrt (2 * ε) ^ 2 → ∀ k N : ℕ, ∃ C : ℝ,
        ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
          ‖iteratedFDeriv ℝ k (fun q => Real.exp (δ * ‖q.2‖ ^ 2 / 2) * ρHP q) p‖ ≤ C) :
    ∃ ρ, IsKineticStationaryDensity b ε ρ ∧ MemSM (centeredProfile b ρ) :=
  exists_isKineticStationaryDensity_memSM_of_hpDensity hn b hb hb_per hb_div ε hε hHP

end StationaryKFP.Provider
