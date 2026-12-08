/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Approximation.ActualPair
import StationaryKFP.Kinetic.KineticStability
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Torus.H1

/-!
# The refined error of the first-order profile

The refined error bounds `prop:refined-error` of `main-ndim-projection.tex` (commit `1f1676f`,
l.3541–3554, proof l.3556–3591). Here `ρ` is a normalized smooth solution of `eq:stationary-kfp`
with centered profile `φ`, `u` is the normalized smooth solution of `eq:stationary-approx`,
`h^ε = φ − (u + ε g[u])` is the error of `prop:stationary-profile`, with `q = Π h^ε`,
`r = (I − Π) h^ε` and the flux defect `𝒟_ε` of `eq:flux-defect`, and `R_u^ε = G u + 𝒯 g[u]` is the
residual (`stationaryResidual b u`). The error
is a bound variable `h` with its defining equation
`h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p` (a consumer passes `rfl`).
* `exists_refined_error_stability_application` (graph node
  `prop:refined-error#stability-application`, `eq:refined-kinetic-error-bounds`, l.3547–3552,
  proof l.3580–3588): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]` such that for
  `0 < ε ≤ ε_b`, `‖𝒟_ε‖_{L²} ≤ C_b 𝔖_ε[R_u^ε] ≤ C_b ε²`,
  `‖q‖_{H¹} ≤ C_b ε⁻¹ 𝔖_ε[R_u^ε] ≤ C_b ε` and
  `‖r‖_𝓗 ≤ C_b (𝔖_ε[R_u^ε] + ε² ‖R_u^ε‖_𝓗) ≤ C_b (ε² + ε^{3/2}) ≤ C_b ε^{3/2}`, with the source
  size `𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}` of `eq:stationary-source-size`
  (l.2143–2152).
* `exists_refined_kinetic_error_bounds` (graph node `prop:refined-error`, l.3541–3554, proof
  l.3556–3591): `‖𝒟_ε‖_{L²} ≤ C_b ε²`, `‖q‖_{H¹} ≤ C_b ε`, `‖r‖_𝓗 ≤ C_b ε^{3/2}`, and in
  particular `‖h^ε‖_𝓗 ≤ C_b ε` (l.3553, l.3589–3590).
The norms are real: `‖f‖_𝓗 = (∫ f² dγ)^{1/2}`,
`‖∇ₓR‖_𝓗 = (Σₖ ∫ (∂ₖR)² dγ)^{1/2}` with `∂ₖ = positionPartial k`,
`‖q‖_{H¹} = (∫ q² + ∫ |∇q|²)^{1/2}`, `‖𝒟_ε‖_{L²} = (∫ |𝒟_ε|²)^{1/2}` and
`‖∫ y R M dy‖_{L²} = (∫ |∫ (R M) y dy|² dx)^{1/2}`, over the cell `torusVolume`, where
`dγ = M(y) dx dy` (`gaussianPhaseMeasure`); `ε^{1/2}` is `Real.sqrt ε` and
`ε^{3/2} = ε * Real.sqrt ε`.

The routes are the source's (l.3556–3591).
* `#stability-application`. By `stationary_pair_hypotheses`
  (`#pair-hypotheses`, l.3557–3561), `h^ε, R_u^ε ∈ 𝒮_M` and the pair satisfies
  `eq:stationary-pair-hypotheses` (l.2101–2108), so `prop:stationary-kinetic-stability`
  (`exists_stationary_kinetic_stability`) applies (l.3561). Next,
  `exists_source_size_stationaryResidual_le` (`#source-size`, l.3562–3579) gives, for `ε ≤ 1`,
  `𝔖_ε[R_u^ε] ≤ C_S ε²` and `‖R_u^ε‖_𝓗 ≤ C_S ε^{−1/2}`, with the same written-out `𝔖_ε`. Then
  `C_A ε⁻¹ · C_S ε² = C_A C_S ε`, `ε² · C_S ε^{−1/2} = C_S ε^{3/2}` and `ε² ≤ ε^{3/2}`, and
  `C_b = C_A + 2 C_A C_S` serves all seven bounds (l.3580–3588).
* `prop:refined-error`. The first three bounds are three of the seven. For the last one,
  `h^ε ∈ 𝒮_M ⊂ 𝓗` and `q` is continuous, so `‖h^ε‖²_𝓗 = ‖q‖²_{L²} + ‖r‖²_𝓗` (Pythagoras for
  `h^ε = q + r`, `integral_sq_eq_integral_maxwellianProjection_sq_add`),
  and `‖h^ε‖_𝓗 ≤ ‖q‖_{L²} + ‖r‖_𝓗 ≤ ‖q‖_{H¹} + ‖r‖_𝓗 ≤ C ε + C ε^{3/2} ≤ 2 C ε` (l.3589–3590).

The theorem `exists_stationary_kinetic_stability` carries the weight premise
`∀ u, IsCorrectedStationaryDensity b ε u → …` (the proof of `lem:resolvent` (i) divides by `u_ε`).
Here it is discharged by the targets' own hypothesis `hu`, so no target of this module carries it.
The solution `u` is the source's own `u_ε`, given as `hu : IsCorrectedStationaryDensity b ε u`
(ruling R6, the given-solution route). The smoothness, the periodicity and
the normalization of `u` are part of the frozen solution class `IsCorrectedStationaryDensity`
(`Defs`). Its positivity enters only through the proved inputs (the residual bounds behind
`#source-size`, and `Kinetic/MacroBounds` behind `exists_stationary_kinetic_stability`), which use
the proved `IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem,
the strong maximum principle, elliptic regularity, or the existence or uniqueness of the
solution: the solution `u` is given. The membership `MemSM (centeredProfile b ρ)` is the explicit
premise of ruling R1, in place of `lem:stationary-kinetic-smoothness` (l.3558), and nothing
assumes the Hairer–Pavliotis results or the uniqueness of `ρ`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  linarith

/-- The arithmetic of `prop:refined-error#stability-application` (l.3580–3588). From the three
bounds of `prop:stationary-kinetic-stability` with constant `C_A`, the source size
`𝔖 ≤ C_S ε²` and `‖R‖_𝓗 ≤ C_S ε^{−1/2}`, every `C ≥ C_A, 2 C_A C_S` gives the seven bounds:
`C_A ε⁻¹ · C_S ε² = C_A C_S ε`, `ε² · C_S ε^{−1/2} = C_S ε^{3/2}` and `ε² ≤ ε^{3/2}`. -/
private theorem stability_application_bounds {ε CA CS C D Q r g A S : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hCA : 0 < CA) (hCS : 0 ≤ CS) (hC₁ : CA ≤ C) (hC₂ : 2 * (CA * CS) ≤ C)
    (hS0 : 0 ≤ S) (hA0 : 0 ≤ A) (hg : 0 ≤ g) (hD : D ≤ CA * S) (hQ : Q ≤ CA / ε * S)
    (hr : r + g ≤ CA * (S + ε ^ 2 * A)) (hA : A ≤ CS / Real.sqrt ε) (hS : S ≤ CS * ε ^ 2) :
    D ≤ C * S ∧ D ≤ C * ε ^ 2 ∧ Q ≤ C / ε * S ∧ Q ≤ C * ε ∧
      r ≤ C * (S + ε ^ 2 * A) ∧ r ≤ C * (ε ^ 2 + ε * Real.sqrt ε) ∧
      r ≤ C * (ε * Real.sqrt ε) := by
  have hK : 0 ≤ CA * CS := mul_nonneg hCA.le hCS
  have hKC : CA * CS ≤ C := by linarith
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have ht : 0 ≤ ε * Real.sqrt ε := mul_nonneg hε.le (Real.sqrt_nonneg ε)
  -- `ε² ≤ ε^{3/2}`, since `ε ≤ ε^{1/2}` for `ε ≤ 1`
  have hεt : ε ^ 2 ≤ ε * Real.sqrt ε := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.2 hε1) hε.le
  -- `C_A 𝔖 ≤ C_A C_S ε²`
  have hDS : CA * S ≤ CA * CS * ε ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hS hCA.le
  -- `C_A ε⁻¹ 𝔖 ≤ C_A C_S ε`
  have hQS : CA / ε * S ≤ CA * CS * ε := by
    calc CA / ε * S ≤ CA / ε * (CS * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hS (div_nonneg hCA.le hε.le)
      _ = CA * CS * ε := by
          rw [div_mul_eq_mul_div, div_eq_iff hε.ne']
          ring
  -- `C_A (𝔖 + ε² ‖R‖) ≤ C_A C_S (ε² + ε^{3/2})`
  have hrS : CA * (S + ε ^ 2 * A) ≤ CA * CS * (ε ^ 2 + ε * Real.sqrt ε) := by
    have h₁ : ε ^ 2 * A ≤ ε ^ 2 * (CS / Real.sqrt ε) := mul_le_mul_of_nonneg_left hA hε2
    have h₂ : ε ^ 2 * (CS / Real.sqrt ε) = CS * (ε * Real.sqrt ε) := by
      rw [show ε ^ 2 * (CS / Real.sqrt ε) = CS * ε * (ε / Real.sqrt ε) by ring, Real.div_sqrt]
      ring
    calc CA * (S + ε ^ 2 * A) ≤ CA * (CS * ε ^ 2 + CS * (ε * Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_left (add_le_add hS (h₁.trans h₂.le)) hCA.le
      _ = CA * CS * (ε ^ 2 + ε * Real.sqrt ε) := by ring
  have hr' : r ≤ CA * (S + ε ^ 2 * A) := by linarith
  -- `C_A C_S (ε² + ε^{3/2}) ≤ 2 C_A C_S ε^{3/2}`
  have hrt : CA * CS * (ε ^ 2 + ε * Real.sqrt ε) ≤ 2 * (CA * CS) * (ε * Real.sqrt ε) := by
    have := mul_le_mul_of_nonneg_left hεt hK
    linarith
  refine ⟨hD.trans (mul_le_mul_of_nonneg_right hC₁ hS0),
    (hD.trans hDS).trans (mul_le_mul_of_nonneg_right hKC hε2),
    hQ.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC₁ hε.le) hS0),
    (hQ.trans hQS).trans (mul_le_mul_of_nonneg_right hKC hε.le),
    hr'.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity)),
    (hr'.trans hrS).trans (mul_le_mul_of_nonneg_right hKC (by positivity)),
    ((hr'.trans hrS).trans hrt).trans (mul_le_mul_of_nonneg_right hC₂ ht)⟩

/-- The arithmetic of `prop:refined-error` (l.3589–3590). From `‖𝒟_ε‖ ≤ C ε²`, `‖q‖_{H¹} ≤ C ε`,
`‖r‖_𝓗 ≤ C ε^{3/2}`, `‖q‖_{L²} ≤ ‖q‖_{H¹}` and `‖h‖_𝓗 ≤ ‖q‖_{L²} + ‖r‖_𝓗`, the constant `2 C`
gives the four bounds, since `ε^{3/2} ≤ ε` for `ε ≤ 1`. -/
private theorem refined_rates {ε C D Q r q N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 < C)
    (hD : D ≤ C * ε ^ 2) (hQ : Q ≤ C * ε) (hr : r ≤ C * (ε * Real.sqrt ε)) (hqQ : q ≤ Q)
    (hN : N ≤ q + r) :
    D ≤ 2 * C * ε ^ 2 ∧ Q ≤ 2 * C * ε ∧ r ≤ 2 * C * (ε * Real.sqrt ε) ∧ N ≤ 2 * C * ε := by
  have h₁ : 0 ≤ C * ε ^ 2 := by positivity
  have h₂ : 0 ≤ C * ε := by positivity
  have h₃ : 0 ≤ C * (ε * Real.sqrt ε) := by positivity
  have h₄ : C * (ε * Real.sqrt ε) ≤ C * ε :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le (Real.sqrt_le_one.2 hε1)) hC.le
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Application of the stability estimate to the actual pair** (graph node
`prop:refined-error#stability-application`, `eq:refined-kinetic-error-bounds`, l.3547–3552, proof
l.3580–3588): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`,
such that for `0 < ε ≤ ε_b`, every normalized smooth solution `ρ` of `eq:stationary-kfp` whose
centered profile `φ` lies in `𝒮_M` (R1) and the normalized smooth solution `u` of
`eq:stationary-approx`, the error `h^ε = φ − (u + ε g[u])` with `q = Π h^ε`, `r = (I − Π) h^ε`
and flux defect `𝒟_ε`, and the residual `R_u^ε = G u + 𝒯 g[u]`:
`‖𝒟_ε‖_{L²} ≤ C_b 𝔖_ε[R_u^ε] ≤ C_b ε²`, `‖q‖_{H¹} ≤ C_b ε⁻¹ 𝔖_ε[R_u^ε] ≤ C_b ε`, and
`‖r‖_𝓗 ≤ C_b (𝔖_ε[R_u^ε] + ε² ‖R_u^ε‖_𝓗) ≤ C_b (ε² + ε^{3/2}) ≤ C_b ε^{3/2}`, with the source
size `𝔖_ε` of `eq:stationary-source-size` (l.2143–2152). -/
theorem exists_refined_error_stability_application (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ h : Vec n × Vec n → ℝ,
      h = (fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * (ε ^ 3 * (Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
                  ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x,
                  ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2 ∂torusVolume)) ∧
          Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤ C * ε ^ 2 ∧
          Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
            C / ε * (ε ^ 3 * (Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
                  ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x,
                  ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2 ∂torusVolume)) ∧
          Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤ C * ε ∧
          Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
            C * (ε ^ 3 * (Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k (stationaryResidual b u) p ^ 2
                  ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x,
                  ‖∫ y, (stationaryResidual b u (x, y) * maxwellian y) • y‖ ^ 2 ∂torusVolume)
              + ε ^ 2 * Real.sqrt (∫ p, stationaryResidual b u p ^ 2 ∂gaussianPhaseMeasure)) ∧
          Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
            C * (ε ^ 2 + ε * Real.sqrt ε) ∧
          Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
            C * (ε * Real.sqrt ε) := by
  obtain ⟨CA, εb, hCA, hεb, hεb1, hstab⟩ :=
    exists_stationary_kinetic_stability hn hb hb_per hb_div
  obtain ⟨CS, hCS, hsrc⟩ := exists_source_size_stationaryResidual_le hn hb hb_per hb_div
  have hK : 0 ≤ CA * CS := mul_nonneg hCA.le hCS
  refine ⟨CA + 2 * (CA * CS), εb, by positivity, hεb, hεb1,
    fun ε hε hεle ρ u hρ hφ hu h hh => ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans hεb1
  -- the pair hypotheses of the actual pair, for the binder `h`
  obtain ⟨hhM, hRM, heq, hmass, hR0⟩ := stationary_pair_hypotheses hb hb_per hb_div hε hρ hφ hu
  rw [← hh] at hhM heq hmass
  -- the stability proposition at the actual pair; its weight premise is discharged by `hu`
  obtain ⟨hD, hQ, hr⟩ := hstab ε hε hεle u hu h _ hhM hRM heq hmass hR0
  -- the source size of the actual residual
  obtain ⟨hA, -, -, -, hS⟩ := hsrc ε hε hε1 u hu
  exact stability_application_bounds hε hε1 hCA hCS (by linarith) (by linarith) (by positivity)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hD hQ hr hA hS

/-- **Refined error bounds for the first-order profile `eq:refined-kinetic-error-bounds`** (graph
node `prop:refined-error`, l.3541–3554, proof l.3556–3591): for `n ≥ 2` there are `C_b > 0` and
`ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized
smooth solution `ρ` of `eq:stationary-kfp` whose centered profile `φ` lies in `𝒮_M` (R1) and the
normalized smooth solution `u` of `eq:stationary-approx`, the error `h^ε = φ − (u + ε g[u])` of
`prop:stationary-profile`, with `q = Π h^ε`, `r = (I − Π) h^ε` and
`𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)`, satisfies `‖𝒟_ε‖_{L²} ≤ C_b ε²`, `‖q‖_{H¹} ≤ C_b ε` and
`‖r‖_𝓗 ≤ C_b ε^{3/2}`; in particular `‖h^ε‖_𝓗 ≤ C_b ε`. -/
theorem exists_refined_kinetic_error_bounds (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ h : Vec n × Vec n → ℝ,
      h = (fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤ C * ε ^ 2 ∧
          Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤ C * ε ∧
          Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
            C * (ε * Real.sqrt ε) ∧
          Real.sqrt (∫ p, h p ^ 2 ∂gaussianPhaseMeasure) ≤ C * ε := by
  obtain ⟨C, εb, hC, hεb, hεb1, happ⟩ :=
    exists_refined_error_stability_application hn hb hb_per hb_div
  refine ⟨2 * C, εb, by positivity, hεb, hεb1, fun ε hε hεle ρ u hρ hφ hu h hh => ?_⟩
  obtain ⟨-, hD, -, hQ, -, -, hr⟩ := happ ε hε hεle ρ u hρ hφ hu h hh
  -- `h^ε ∈ 𝒮_M`, so Pythagoras `‖h‖²_𝓗 = ‖q‖²_{L²} + ‖r‖²_𝓗` holds
  have hhM : MemSM h := by
    rw [hh]
    exact (stationary_pair_hypotheses hb hb_per hb_div hε hρ hφ hu).1
  have hpyth := integral_sq_eq_integral_maxwellianProjection_sq_add hhM.memLp
    (memLp_torus_of_continuous hhM.contDiff_maxwellianProjection.continuous)
  -- `‖h‖_𝓗 ≤ ‖q‖_{L²} + ‖r‖_𝓗`
  have hN : Real.sqrt (∫ p, h p ^ 2 ∂gaussianPhaseMeasure) ≤
      Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)
        + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) := by
    rw [hpyth]
    exact sqrt_add_le_sqrt_add_sqrt (integral_nonneg fun x => sq_nonneg _)
      (integral_nonneg fun p => sq_nonneg _)
  -- `‖q‖_{L²} ≤ ‖q‖_{H¹}`
  have hq : Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume) ≤
      Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
        + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _))
  exact refined_rates hε (hεle.trans hεb1) hC hD hQ hr hq hN

end StationaryKFP
