/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Kinetic.HPCorrespondence
import StationaryKFP.Kinetic.CenteredProfileSM

/-!
# The conditional anchor in the library

`exists_isKineticStationaryDensity_memSM_of_hpDensity` is the library form of the frozen
conditional anchor `exists_isKineticStationaryDensity_of_hpDensity` (manifest entry
`stationary_kfp_existence_of_hp_v1`, ruling R8), with the frozen statement as a Lean expression.
The forward direction of the converse lemma (`hpDensity_iff_exists_gaussianWeighted`) gives a
normalized stationary kinetic density `ρ` whose Gaussian-weighted profile `e^{ν|v|²/2} ρ` has
bounded derivatives for every `ν ∈ (0, 1)`; the `𝒮_M` derivation of Appendix
`app:weighted-smoothness` (`memSM_centeredProfile_of_exp_mul_bounded`,
`main-ndim-projection.tex`, commit `1f1676f`, l.5442–5482) then puts its centered profile in
`𝒮_M`, at `ν = 3/4`, one of the values `ν ∈ (1/2, 1)` of l.5442.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **The conditional anchor** (library form of `exists_isKineticStationaryDensity_of_hpDensity`),
from the converse lemma and the `𝒮_M` derivation at `ν = 3/4`. -/
theorem exists_isKineticStationaryDensity_memSM_of_hpDensity (hn : 2 ≤ n) (b : Vec n → Vec n)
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
    ∃ ρ, IsKineticStationaryDensity b ε ρ ∧ MemSM (centeredProfile b ρ) := by
  obtain ⟨ρ, hρ, hbd⟩ :=
    (hpDensity_iff_exists_gaussianWeighted hn b hb hb_per hb_div ε hε).1 hHP
  refine ⟨ρ, hρ, memSM_centeredProfile_of_exp_mul_bounded hb hb_per hρ.1 hρ.2.1
    (ν := 3 / 4) (by norm_num) fun k => ?_⟩
  obtain ⟨C, hC⟩ := hbd (3 / 4) (by norm_num) (by norm_num) k 0
  exact ⟨C, fun p => by simpa using hC p⟩

end StationaryKFP
