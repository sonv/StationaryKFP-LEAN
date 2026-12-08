/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.SelectedLimit

/-!
# Provider: Theorem `thm:selected-stationary-limit`

This module is the registered provider of the frozen anchor
`StationaryKFP.selected_stationary_limit` (`StationaryKFP/Frozen/SelectedStationaryLimit.lean`,
manifest entry `thm_selected_stationary_limit_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.selected_stationary_limit`, from ordinary implementation modules; the
anchor was sealed on 2026-11-24 under ruling R7, by changing only its proof body. The frozen
statement is Theorem `thm:selected-stationary-limit` of `main-ndim-projection.tex` (commit
`1f1676f`, l.464–490, proof l.3942–4105, with `lem:limit-uniqueness` l.3835–3940), under rulings
R2 and R3.

The proof is one application of the library theorem
`StationaryKFP.exists_selected_stationary_limit` (`StationaryKFP.Macroscopic.SelectedLimit`),
whose statement is the frozen statement as a Lean expression. It follows
the paper's own route: Rellich on the torus, proved in the library by Fourier tails
(`StationaryKFP.Torus.Rellich`); the Sobolev chain rule in the forms its use sites need (`C¹`
outer functions with bounded derivative, the truncations `T_k` with Stampacchia's level-set fact,
the reciprocal and the bounded product rule; `StationaryKFP.Torus.H1ChainRule` and
`StationaryKFP.Torus.H1Truncation`); `lem:limit-uniqueness` as written
(`StationaryKFP.Macroscopic.LimitUniqueness`); and Steps 1–6 of the proof
(`StationaryKFP.Macroscopic.SelectedLimitSteps` and `StationaryKFP.Macroscopic.SelectedLimit`).

The solution `u` of `eq:stationary-approx` enters only through
`IsCorrectedStationaryDensity b ε (u ε)`; the solutions `u_{ε_j}` that the source presupposes in
Step 1 (l.3958) are taken from `exists_isCorrectedStationaryDensity`. Inside library lemmas the
proof also reaches the positivity of the Kato–Hopf route (through the stationary bounds in Step 1),
the density lemma of `Torus/H1Density` (smooth functions first, in the chain rule), the Parseval and
coefficient identities of `Torus/FourierParseval` and `Torus/FourierWeakGradient` (in Rellich), and
the zero-gradient lemma of `Torus/ZeroWeakGradient`, proved with Mathlib's bump-function
convolution, for the Poincaré step of `lem:limit-uniqueness` (l.3929–3930). Nothing assumes the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, the Hairer–Pavliotis
results, an `H⁻¹` duality argument, a mollifier library, outside code or any frozen anchor.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Theorem `thm:selected-stationary-limit`**, the registered provider of the frozen anchor
`thm_selected_stationary_limit_v1` (`StationaryKFP/Frozen/SelectedStationaryLimit.lean`;
`main-ndim-projection.tex`, commit `1f1676f`, l.464–490), with the frozen statement as the same
Lean expression. Exactly one `u₀ ∈ 𝓘_b` (up to null sets) solves the normalized variational
problem; it is bounded above and away from zero, every family of corrected stationary densities
converges to it strongly in `H¹(𝕋ⁿ)` as `ε → 0⁺`, and `u₀ ≡ 1` exactly when `κ_b = ∇·c` is
orthogonal to every first integral. An application of
`StationaryKFP.exists_selected_stationary_limit`. -/
theorem selected_stationary_limit (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ u₀ : Vec n → ℝ, ∃ Du₀ : Vec n → Vec n, IsSelectedLimit b u₀ Du₀ ∧
      (∀ w Dw, IsSelectedLimit b w Dw → w =ᵐ[volume] u₀) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᵐ x, c ≤ u₀ x ∧ u₀ x ≤ C) ∧
      (∀ u : ℝ → Vec n → ℝ, (∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) →
        Tendsto (fun ε => h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x))
          (𝓝[>] 0) (𝓝 0)) ∧
      ((u₀ =ᵐ[volume] fun _ => 1) ↔
        ∀ φ Dφ, IsFirstIntegral b φ Dφ →
          ∫ x, φ x * divergence (acceleration b) x ∂torusVolume = 0) :=
  exists_selected_stationary_limit hn b hb hb_per hb_div

end StationaryKFP.Provider
