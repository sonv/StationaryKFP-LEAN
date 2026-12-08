/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.IntroRate

/-!
# Provider: Theorem `thm:intro-rate`

This module is the registered provider of the frozen anchor
`StationaryKFP.rate_iff_transport_corrector` (`StationaryKFP/Frozen/RateIffTransportCorrector.lean`,
manifest entry `thm_intro_rate_v1`). It proves the exact frozen statement as
`StationaryKFP.Provider.rate_iff_transport_corrector`, from ordinary implementation modules; the
anchor was sealed on 2026-11-19 under ruling R7, by changing only its proof body. The frozen
statement is Theorem `thm:intro-rate` of `main-ndim-projection.tex` (commit `1f1676f`, l.561–577,
proof l.5079–5088), under rulings R1, R2 and R3.

The proof is one application of the library theorem
`StationaryKFP.rate_iff_exists_isTransportCorrector` (`StationaryKFP.Approximation.IntroRate`),
whose statement is the frozen statement as a Lean expression. It follows
ruling R6's route "Theorem 1.4 without citing Theorem 1.3": every citation of Theorem
`thm:selected-stationary-limit` on the root's path is discharged by the frozen premise
`IsSelectedLimit b u₀ Du₀` (its first two conjuncts, `u₀ ∈ 𝓘_b` and mass one) or by the rate
hypothesis itself. The frozen anchor of Theorem 1.3 and its provider are not used, and Theorems
1.1 and 1.2 enter only through their library forms `exists_weighted_L2_approximation` and
`exists_projection_structure`, never through their frozen anchors or providers.

The solution `u` of `eq:stationary-approx` enters only through
`IsCorrectedStationaryDensity b ε (u ε)`, and `ρ` only through
`IsKineticStationaryDensity b ε (ρ ε)` and `MemSM (centeredProfile b (ρ ε))`, the explicit premise
of ruling R1. Inside the proofs of the library modules, the existence of the positive normalized
solution at the same `ε` (`exists_isCorrectedStationaryDensity`) enters only through conclusion (i)
of `lem:resolvent` (`exists_h1Norm_le_mul_hMinusOneNorm_h1`) and the library form of Theorem 1.2.
Nothing assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity,
Rellich's theorem, the Sobolev chain rule, the Hairer–Pavliotis results or the uniqueness of `ρ`.

The anchor's frozen file imports this module, and this module imports no frozen file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP.Provider

variable {n : ℕ}

/-- **Theorem `thm:intro-rate`**, the registered provider of the frozen anchor
`thm_intro_rate_v1` (`StationaryKFP/Frozen/RateIffTransportCorrector.lean`;
`main-ndim-projection.tex`, commit `1f1676f`, l.561–577), with the frozen statement as the same
Lean expression. With `u₀` a selected limit, `‖u_ε − u₀‖_{H¹} = O(ε)` if and only if the transport
corrector equation `b·∇χ = Gu₀` has a solution `χ ∈ H¹(𝕋ⁿ)` in `H⁻¹`; under this condition
`‖ρ_ε − M_b u₀‖_{L²(M_b⁻¹)} = O(ε)`, and this rate is sharp whenever `b` is non-constant. An
application of `StationaryKFP.rate_iff_exists_isTransportCorrector`. -/
theorem rate_iff_transport_corrector (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    (u₀ : Vec n → ℝ) (Du₀ : Vec n → Vec n) (hu₀ : IsSelectedLimit b u₀ Du₀)
    (u : ℝ → Vec n → ℝ) (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    ((∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
        h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ≤ ENNReal.ofReal (C * ε)) ↔
      ∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b u₀ Du₀ χ) ∧
    ((∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b u₀ Du₀ χ) →
      ∀ ρ : ℝ → Vec n × Vec n → ℝ,
        (∀ ε, 0 < ε → IsKineticStationaryDensity b ε (ρ ε) ∧ MemSM (centeredProfile b (ρ ε))) →
        (∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
          weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1) ≤
            ENNReal.ofReal (C * ε)) ∧
        ((¬ ∃ b₀, ∀ x, b x = b₀) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] 0,
          ENNReal.ofReal (c * ε) ≤
            weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1))) :=
  rate_iff_exists_isTransportCorrector hn b hb hb_per hb_div u₀ Du₀ hu₀ u hu

end StationaryKFP.Provider
