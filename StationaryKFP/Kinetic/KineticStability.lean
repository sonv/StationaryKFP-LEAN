/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Kinetic.FluxDefectEstimate
import StationaryKFP.Kinetic.MacroMicroBounds

/-!
# Conditional stationary kinetic stability through the flux defect

The proof of `prop:stationary-kinetic-stability` in
`main-ndim-projection.tex` (commit `1f1676f`; l.2972–2989), its step
`prop:stationary-kinetic-stability#final-absorption` (graph node of that name, l.2972–2985), and
the proposition itself (graph node `prop:stationary-kinetic-stability`, l.2141–2167). Let `b` be a
smooth, `ℤⁿ`-periodic, incompressible flow and let `h, R ∈ 𝒮_M` satisfy
`eq:stationary-pair-hypotheses` (l.2101–2108). With `q = Π h`, `r = (I − Π) h`, the flux defect
`𝒟_ε` of `eq:flux-defect` (l.2117–2125) and the source size
`𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}` (`eq:stationary-source-size`,
l.2143–2152):

* `exists_stationary_kinetic_stability_final_absorption` (`#final-absorption`): with
  `C_b ε_b ≤ 1/2`, the substituted bound
  `‖𝒟_ε‖_{L²} ≤ C_b ε ‖𝒟_ε‖_{L²} + C_b (ε³ + ε^{7/2}) ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R`
  (l.2973–2982), `ε^{7/2} ≤ ε³` (l.2983), and the absorbed bound `‖𝒟_ε‖_{L²} ≤ 4 C_b 𝔖_ε[R]`
  (l.2984–2985);
* `exists_stationary_kinetic_stability` (the proposition, `eq:stationary-kinetic-stability`):
  `‖𝒟_ε‖_{L²} ≤ C_b 𝔖_ε[R]`, `‖q‖_{H¹} ≤ C_b ε⁻¹ 𝔖_ε[R]` and
  `‖r‖_𝓗 + ‖∇_y r‖_𝓗 ≤ C_b (𝔖_ε[R] + ε² ‖R‖_𝓗)`.

The norms are the real integrals of `Kinetic/MacroMicroBounds` and `Kinetic/FluxDefectEstimate`,
with `‖q‖_{H¹} = (‖q‖²_{L²} + ‖∇ₓq‖²_{L²})^{1/2}` and `ε^{7/2} = ε³ √ε`. The source size is written
out exactly as in `prop:refined-error#source-size` (`exists_source_size_stationaryResidual_le`),
so `Approximation/RefinedError` substitutes it with no conversion.

**Route.** Substitute `eq:basic-micro-by-flux` (`exists_basic_micro_by_flux`, graph node
`lem:basic-stationary-macro-micro#micro-closure`), `‖r‖_𝓗 ≤ C₂ ‖𝒟_ε‖_{L²} + C₂ ε² ‖R‖_𝓗`, into
`eq:stationary-flux-defect-estimate` (`exists_stationary_flux_defect_estimate`, graph node
`lem:stationary-flux-defect-estimate`); the constant is `C₇ C₂ + C₇`. Since `ε ≤ 1`,
`ε^{7/2} ≤ ε³`, and `C_b ε ≤ C_b ε_b ≤ 1/2` absorbs the first term:
`‖𝒟_ε‖_{L²} ≤ 2 (2 C_b ε³ ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R) ≤ 4 C_b 𝔖_ε[R]`. The other two
bounds of the proposition are `lem:basic-stationary-macro-micro`
(`exists_basic_stationary_macro_micro`), with `√(a + b) ≤ √a + √b` for `‖q‖_{H¹}`.

**The weight premise.** Both targets carry the premise
`∀ u, IsCorrectedStationaryDensity b ε u → …`, right after `∀ ε, 0 < ε → ε ≤ ε_b →`, inherited
from `Kinetic/MacroBounds`: the proof of `lem:resolvent` (i) divides by the normalized smooth
solution `u_ε` of `eq:stationary-approx` at the same `ε` (l.2012–2016). The premise is
discharged by the roots' own hypotheses (Theorems 1.1 and 1.2 (a) quantify over `u`) or
by the existence of `u_ε`; `Approximation/RefinedError` discharges it with its own `hu`. The
solution enters only as this weight, inside those bounds: its smoothness and periodicity are
part of the frozen solution class `IsCorrectedStationaryDensity` (`Defs`), and its positivity is
the proved `IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem, the
strong maximum principle, elliptic regularity, or the existence or uniqueness of the solution.

**Ranges and constants.** Every constant is chosen before `ε`, `u`, `h` and `R`, and depends only
on `n` and `b` (l.641–643). `#final-absorption` takes `ε_b` below the `ε_b` of the two inputs and
below `(2 C_b)⁻¹`; the proposition takes the minimum of the `ε_b` of `#final-absorption` and of
`lem:basic-stationary-macro-micro`, so `ε_b ∈ (0, 1]`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## Real inequalities -/

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have e : (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) := by ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at e
  have : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  linarith

/-- The arithmetic of `#final-absorption` (l.2972–2985), with `a = ‖𝒟_ε‖_{L²}`, `s = ‖r‖_𝓗`,
`g = ‖∇_y r‖_𝓗`, `p = ‖R‖_𝓗`, `p' = ‖∇ₓR‖_𝓗`, `m = 𝓜_R` and `t = ε^{1/2}`: the flux-defect
estimate `hA`, `eq:basic-micro-by-flux` `hB`, `t ≤ 1` and `C ε ≤ 1/2`. -/
private theorem final_absorption_arith {ε t C₇ C₂ C a s g p p' m : ℝ} (hε : 0 < ε)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hC₇ : 0 ≤ C₇) (hC₂ : 0 ≤ C₂) (hC : C = C₇ * C₂ + C₇)
    (hCε : C * ε ≤ 1 / 2) (ha : 0 ≤ a) (hg : 0 ≤ g) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hm : 0 ≤ m)
    (hA : a ≤ C₇ * ε * s + C₇ * ε ^ 3 * t * p + C₇ * ε ^ 3 * p' + C₇ * ε ^ 2 * m)
    (hB : g + s ≤ C₂ * a + C₂ * ε ^ 2 * p) :
    a ≤ C * ε * a + C * (ε ^ 3 + ε ^ 3 * t) * p + C * ε ^ 3 * p' + C * ε ^ 2 * m ∧
      ε ^ 3 * t ≤ ε ^ 3 ∧
      a ≤ 4 * C * (ε ^ 3 * (p + p') + ε ^ 2 * m) := by
  -- The substitution (l.2973–2982).
  have hs : s ≤ C₂ * a + C₂ * ε ^ 2 * p := by linarith
  have hsA := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C₇ * ε)
  have k1 : 0 ≤ C₇ * ε * a := by positivity
  have k2 : 0 ≤ C₇ * ε ^ 3 * p := by positivity
  have k3 : 0 ≤ C₇ * C₂ * ε ^ 3 * t * p := by positivity
  have k4 : 0 ≤ C₇ * C₂ * ε ^ 3 * p' := by positivity
  have k5 : 0 ≤ C₇ * C₂ * ε ^ 2 * m := by positivity
  have h1 : a ≤ C * ε * a + C * (ε ^ 3 + ε ^ 3 * t) * p + C * ε ^ 3 * p' + C * ε ^ 2 * m := by
    rw [hC]
    linarith
  -- `ε^{7/2} ≤ ε³` (l.2983).
  have h2 : ε ^ 3 * t ≤ ε ^ 3 := mul_le_of_le_one_right (by positivity) ht1
  refine ⟨h1, h2, ?_⟩
  -- The absorption (l.2984–2985).
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have h3 : C * ε * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right hCε ha
  have h4 : C * (ε ^ 3 * t) * p ≤ C * ε ^ 3 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) hp
  have k6 : 0 ≤ C * ε ^ 3 * p' := by positivity
  have k7 : 0 ≤ C * ε ^ 2 * m := by positivity
  linarith

/-- The arithmetic of the proposition (l.2986–2988), with `σ = 𝔖_ε[R]`, `a = ‖𝒟_ε‖_{L²}`,
`q₁ = ‖q‖_{L²}`, `q₂ = ‖∇ₓq‖_{L²}`, `qq = ‖q‖_{H¹}`, `g = ‖∇_y r‖_𝓗`, `s = ‖r‖_𝓗` and
`p = ‖R‖_𝓗`: `#final-absorption` `hA` and the two bounds of `lem:basic-stationary-macro-micro`,
with the constant `4 C₈ (C₃ + 1) + C₃`. -/
private theorem stability_arith {ε C₈ C₃ σ a q₁ q₂ qq g s p : ℝ} (hε : 0 < ε) (hC₈ : 0 < C₈)
    (hC₃ : 0 < C₃) (hσ : 0 ≤ σ) (hp : 0 ≤ p) (hA : a ≤ 4 * C₈ * σ)
    (hB1 : q₁ + q₂ ≤ C₃ / ε * a) (hB2 : g + s ≤ C₃ * a + C₃ * ε ^ 2 * p)
    (hqq : qq ≤ q₁ + q₂) :
    a ≤ (4 * C₈ * (C₃ + 1) + C₃) * σ ∧
      qq ≤ (4 * C₈ * (C₃ + 1) + C₃) / ε * σ ∧
      s + g ≤ (4 * C₈ * (C₃ + 1) + C₃) * (σ + ε ^ 2 * p) := by
  set C := 4 * C₈ * (C₃ + 1) + C₃ with hC
  have hC₈₃ : 0 < C₈ * C₃ := mul_pos hC₈ hC₃
  have hC1 : 4 * C₈ ≤ C := by linarith
  have hC2 : 4 * C₈ * C₃ ≤ C := by linarith
  have hC3 : C₃ ≤ C := by linarith
  refine ⟨hA.trans (mul_le_mul_of_nonneg_right hC1 hσ), ?_, ?_⟩
  · have h2a : C₃ / ε * a ≤ C₃ / ε * (4 * C₈ * σ) := mul_le_mul_of_nonneg_left hA (by positivity)
    have h2b : C₃ / ε * (4 * C₈ * σ) = 4 * C₈ * C₃ * (σ / ε) := by ring
    have h2c : 4 * C₈ * C₃ * (σ / ε) ≤ C * (σ / ε) :=
      mul_le_mul_of_nonneg_right hC2 (by positivity)
    have h2d : C * (σ / ε) = C / ε * σ := by ring
    linarith
  · have h3a : C₃ * a ≤ C₃ * (4 * C₈ * σ) := mul_le_mul_of_nonneg_left hA hC₃.le
    have h3b : 4 * C₈ * C₃ * σ ≤ C * σ := mul_le_mul_of_nonneg_right hC2 hσ
    have h3c : C₃ * (ε ^ 2 * p) ≤ C * (ε ^ 2 * p) :=
      mul_le_mul_of_nonneg_right hC3 (by positivity)
    linarith

/-! ## The final absorption -/

/-- **The final `ε_b` choice and the flux-defect bound** (graph node
`prop:stationary-kinetic-stability#final-absorption`; proof of
`prop:stationary-kinetic-stability`, l.2972–2985): for `n ≥ 2` there are `C_b > 0` and
`ε_b ∈ (0, 1]` with `C_b ε_b ≤ 1/2`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`,
every normalized smooth solution `u` of `eq:stationary-approx` (the weight premise) and all
`h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`: substituting `eq:basic-micro-by-flux`
into `eq:stationary-flux-defect-estimate` gives
`‖𝒟_ε‖_{L²} ≤ C_b ε ‖𝒟_ε‖_{L²} + C_b (ε³ + ε^{7/2}) ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R`
(l.2973–2982); `ε^{7/2} ≤ ε³` (l.2983); and absorbing the first term gives
`‖𝒟_ε‖_{L²} ≤ 4 C_b 𝔖_ε[R]` (l.2984–2985), with the source size
`𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}` of `eq:stationary-source-size`. -/
theorem exists_stationary_kinetic_stability_final_absorption (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ C * εb ≤ 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
              + C * (ε ^ 3 + ε ^ 3 * Real.sqrt ε)
                * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume) ∧
          ε ^ 3 * Real.sqrt ε ≤ ε ^ 3 ∧
          Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            4 * C * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) := by
  obtain ⟨C₇, ε₇, hC₇, hε₇, hε₇1, h7⟩ :=
    exists_stationary_flux_defect_estimate hn hb hb_per hb_div
  obtain ⟨C₂, ε₂, hC₂, hε₂, -, h2⟩ := exists_basic_micro_by_flux hn hb hb_per hb_div
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C₇ * C₂ + C₇ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCdef]; positivity
  obtain ⟨εb, hεbdef⟩ : ∃ εb : ℝ, εb = min (min ε₇ ε₂) (2 * C)⁻¹ := ⟨_, rfl⟩
  have hεb7 : εb ≤ ε₇ := by rw [hεbdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεb2 : εb ≤ ε₂ := by rw [hεbdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hCεb : C * εb ≤ 1 / 2 := by
    calc C * εb ≤ C * (2 * C)⁻¹ :=
          mul_le_mul_of_nonneg_left (by rw [hεbdef]; exact min_le_right _ _) hC0.le
      _ = 1 / 2 := by field_simp
  have hεb0 : 0 < εb := by rw [hεbdef]; exact lt_min (lt_min hε₇ hε₂) (by positivity)
  refine ⟨C, εb, hC0, hεb0, hεb7.trans hε₇1, hCεb,
    fun ε hε hεle u hu h R hh hR heq hmass hR0 => ?_⟩
  have hε1 : ε ≤ 1 := (hεle.trans hεb7).trans hε₇1
  exact final_absorption_arith hε (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hε1) hC₇.le hC₂.le
    hCdef ((mul_le_mul_of_nonneg_left hεle hC0.le).trans hCεb) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (h7 ε hε (hεle.trans hεb7) u hu h R hh hR heq hmass hR0)
    (h2 ε hε (hεle.trans hεb2) u hu h R hh hR heq hmass hR0)

/-! ## The proposition -/

/-- **Conditional stationary kinetic stability through the flux defect
`eq:stationary-kinetic-stability`** (graph node `prop:stationary-kinetic-stability`, l.2141–2167,
proof l.2972–2989): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and
`b`, such that for `0 < ε ≤ ε_b`, every normalized smooth solution `u` of `eq:stationary-approx`
(the weight premise) and all `h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`
(l.2101–2108), with `q = Π h`, `r = (I − Π) h`, the flux defect `𝒟_ε` and the source size
`𝔖_ε[R] = ε³ (‖R‖_𝓗 + ‖∇ₓR‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}` (`eq:stationary-source-size`,
l.2143–2152): `‖𝒟_ε‖_{L²} ≤ C_b 𝔖_ε[R]`, `‖q‖_{H¹} ≤ C_b ε⁻¹ 𝔖_ε[R]` and
`‖r‖_𝓗 + ‖∇_y r‖_𝓗 ≤ C_b (𝔖_ε[R] + ε² ‖R‖_𝓗)`. -/
theorem exists_stationary_kinetic_stability (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) ∧
          Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
            C / ε * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) ∧
          Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                  ∂gaussianPhaseMeasure) ≤
            C * (ε ^ 3 * (Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure))
              + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)
              + ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)) := by
  obtain ⟨C₈, ε₈, hC₈, hε₈, hε₈1, -, h8⟩ :=
    exists_stationary_kinetic_stability_final_absorption hn hb hb_per hb_div
  obtain ⟨C₃, ε₃, hC₃, hε₃, -, h3⟩ := exists_basic_stationary_macro_micro hn hb hb_per hb_div
  refine ⟨4 * C₈ * (C₃ + 1) + C₃, min ε₈ ε₃, by positivity, lt_min hε₈ hε₃,
    (min_le_left _ _).trans hε₈1, fun ε hε hεle u hu h R hh hR heq hmass hR0 => ?_⟩
  have hB := h3 ε hε (hεle.trans (min_le_right _ _)) u hu h R hh hR heq hmass hR0
  exact stability_arith hε hC₈ hC₃ (by positivity) (Real.sqrt_nonneg _)
    (h8 ε hε (hεle.trans (min_le_left _ _)) u hu h R hh hR heq hmass hR0).2.2 hB.1 hB.2
    (sqrt_add_le_sqrt_add_sqrt (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))

end StationaryKFP
