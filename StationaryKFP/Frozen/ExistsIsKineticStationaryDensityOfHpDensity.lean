/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import StationaryKFP.Defs
public import StationaryKFP.Provider.ExistsIsKineticStationaryDensityOfHpDensity

/-!
# Frozen statement: the stationary kinetic density from the Hairer–Pavliotis theorem (App. A)

Author-approved Lean statement of the existence of the normalized stationary kinetic density (§1.1)
of `main-ndim-projection.tex` (commit `1f1676f`, lines 219–241, with Lemma
`lem:stationary-kinetic-smoothness` (lines 1599–1603) and Appendix `app:weighted-smoothness` (lines
5363–5483)), conditional on the conclusion of the theorem that the appendix cites: M. Hairer and
G. A. Pavliotis, *Periodic homogenization for hypoelliptic diffusions*, J. Stat. Phys. 117 (2004),
Theorem 3.1 (p. 267). It is manifest entry `stationary_kfp_existence_of_hp_v1` of
`frozen-manifest.json`, approved under author ruling R8 (`AUTHOR_RULINGS.md`), which carries out
ruling R6, item 1. Its conclusion is the statement of manifest entry `stationary_kfp_existence_v1`
(rulings R1, R2, R4 and R5), which stays as it is.

Every byte of this file outside the proof region between the proof markers is frozen. The proof is
the manifest-authorized placeholder of state `DRAFT_SORRY`: the statement is final but unproved, and
no other module may import this file until it is sealed. The registered provider
`StationaryKFP.Provider.ExistsIsKineticStationaryDensityOfHpDensity` will prove the statement;
sealing changes only the proof body, to a one-line application of
`StationaryKFP.Provider.exists_isKineticStationaryDensity_of_hpDensity`. A defect in the
statement requires an author-approved versioned successor, never an edit in place.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Existence of a normalized stationary kinetic density in the class `𝒮_M`, from the
Hairer–Pavliotis theorem**: the conclusion of `exists_isKineticStationaryDensity`, under one
hypothesis `hHP`. The hypothesis is the conclusion of Hairer–Pavliotis 2004, Theorem 3.1 (p. 267),
for their drift `v = b` with `τ = ε` and `σ = √(2ε)`, as Appendix `app:weighted-smoothness`
applies it (l.5392–5398, l.5427–5441), written as a PDE in their variables `(x, y)`, which the
appendix writes `(x, ξ)`, with `ξ = √ε v` (l.5375–5376, l.5397). It asserts a function `ρ_HP` with
these properties of the density of their invariant measure:
- `ρ_HP` is smooth (p. 263, p. 267) and is a function on their state space `𝕋ⁿ × ℝⁿ`, whose torus
  has period 1 (p. 261, p. 268): it is `ℤⁿ`-periodic in `x`;
- `L̃ ρ_HP = 0` at every point, where `L̃` is the formal adjoint of their generator (2.3)
  (p. 263, p. 268), written term by term in divergence form; this is the display
  `L̃ e^{-δ|y|²/2} g = 0` at the end of their proof (p. 269);
- `ρ_HP` has total mass one: their invariant measure is unique (p. 263) and is the limit in total
  variation of the transition probabilities (Theorem 3.7 and its proof, p. 271), and the appendix
  calls it an invariant probability measure (l.5427–5428);
- for every `δ ∈ (0, 2σ⁻²)` the function `e^{δ|ξ|²/2} ρ_HP` lies in their Schwartz space `𝒮` on
  `𝕋ⁿ × ℝⁿ` ((3.1), p. 267): every derivative, in `x` and `ξ` jointly, is bounded by
  `C (1 + |ξ|)^{-N}` for every `N`, uniformly in `x`. Their proof shows `‖Λ^γ g‖ < ∞` for every
  `γ`, with `Λ² = 1 − Δₓ − Δ_y + |y|²` (p. 269).

Uniqueness and positivity of `ρ_HP` are not assumed. Appendix `app:weighted-smoothness` derives the
conclusion from this hypothesis by the rescaling `ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` (l.5415–5426)
and the `𝒮_M` argument (l.5442–5482), so the results of Hairer–Pavliotis that the appendix cites
are the only input this statement leaves unchecked. The lemma
`hpDensity_iff_exists_isKineticStationaryDensity` states the hypothesis in the paper's variables.
Manifest entry `stationary_kfp_existence_of_hp_v1`, author ruling R8. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact @Provider.exists_isKineticStationaryDensity_of_hpDensity n hn b hb hb_per hb_div ε hε hHP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end StationaryKFP
-- FROZEN_ANCHOR_SUFFIX_END
