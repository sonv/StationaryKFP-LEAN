/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.HpDensityIffExistsIsKineticStationaryDensity

/-!
# Frozen statement: the Hairer–Pavliotis conclusion in the variables of the paper (App. A)

Author-approved Lean statement of the change of variables of Appendix `app:weighted-smoothness` of
`main-ndim-projection.tex` (commit `1f1676f`, lines 5363–5483, with `eq:stationary-kfp` and its
normalization in lines 219–241), applied to the conclusion of the theorem that the appendix cites:
M. Hairer and G. A. Pavliotis, *Periodic homogenization for hypoelliptic diffusions*, J. Stat. Phys.
117 (2004), Theorem 3.1 (p. 267). It is manifest entry `stationary_kfp_hp_iff_v1` of
`frozen-manifest.json`, approved under author ruling R8 (`AUTHOR_RULINGS.md`), which carries out
ruling R6, item 1: the conditional anchor `stationary_kfp_existence_of_hp_v1` comes with this
converse lemma.

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.HpDensityIffExistsIsKineticStationaryDensity` will prove the statement;
sealing changes only the proof body, to a one-line application of
`StationaryKFP.Provider.hpDensity_iff_exists_isKineticStationaryDensity`. A defect in the
statement requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **The Hairer–Pavliotis conclusion in the paper's variables.** The left side is, verbatim, the
hypothesis of `exists_isKineticStationaryDensity_of_hpDensity`: the conclusion of Hairer–Pavliotis
2004, Theorem 3.1 (p. 267), for their drift `v = b` with `τ = ε` and `σ = √(2ε)`, written as a PDE
in their variables `(x, y)`, which Appendix `app:weighted-smoothness` writes `(x, ξ)`. It holds if
and only if `eq:stationary-kfp` has a smooth solution `ρ` on `𝕋ⁿ × ℝⁿ` with total mass one such
that, for every `ν ∈ (0, 1)`, every derivative of `e^{ν|v|²/2} ρ`, in `x` and `v` jointly, is
bounded by `C (1 + |v|)^{-N}` for every `N`, uniformly in `x`. The two sides correspond by the
change of variables of the appendix: `ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` (l.5392–5423) and `ν = δε`
(l.5435–5450), under which `δ ∈ (0, 2σ⁻²) = (0, ε⁻¹)` becomes `ν ∈ (0, 1)` and the forward
equation `L̃ ρ_HP = 0` becomes `eq:stationary-kfp` (l.5424–5426). So the hypothesis of the
conditional anchor is exactly this statement about `ρ`, written in the variables of
Hairer–Pavliotis: this lemma checks the change of variables, and the conditional anchor adds the
`𝒮_M` argument of l.5442–5482. Manifest entry `stationary_kfp_hp_iff_v1`, author ruling R8. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.hpDensity_iff_exists_isKineticStationaryDensity n hn b hb hb_per hb_div ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
