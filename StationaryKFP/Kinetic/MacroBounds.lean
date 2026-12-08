/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Kinetic.MacroEquation
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Macroscopic.ResolventEstimate
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.L2NormIntegral
import StationaryKFP.Torus.SobolevBridges

/-!
# The macroscopic bounds

The macroscopic bounds `eq:basic-macro-resolvent` of
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:basic-stationary-macro-micro#macro-bounds`, l.2299–2306, Step 2 of the proof, l.2345–2348).
For `n ≥ 2`, a smooth periodic divergence-free flow `b`, `ε > 0`, and a pair `(h, R)` with
`h ∈ 𝒮_M`, `𝒯h − ε⁻¹Lh = −εR`, `∫∫ h M = 0` and `Π R = 0` (`eq:stationary-pair-hypotheses`,
l.2101–2108), with `q = Π h` and the flux defect `𝒟_ε` of `eq:flux-defect` (l.2117–2125):
* `exists_torusL2Norm_maxwellianProjection_add_le` (form (D)):
  `‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ C_b ε⁻¹ ‖𝒟_ε‖_{L²}`, in the frozen `torusL2Norm`;
* `exists_sq_mul_integral_maxwellianProjection_sq_add_le` (the squared corollary (D')):
  `ε² (‖q‖²_{L²} + ‖∇ₓq‖²_{L²}) ≤ C_b ‖𝒟_ε‖²_{L²}`, in real integrals.

**Route.** Both apply the divergence form (C) of the smooth resolvent estimate
(`exists_resolvent_estimate_of_eq_neg_divergence`, `Macroscopic/ResolventEstimate`) to `w = q`
and `D = 𝒟_ε`; the bound `‖∇ₓ·𝒟_ε‖_{H⁻¹} ≤ ‖𝒟_ε‖_{L²}` of l.2347 is the Cauchy–Schwarz step
inside (C). The function `q` is smooth (`MemSM.contDiff_maxwellianProjection`) and periodic
(`IsPeriodicInPosition.isPeriodic_maxwellianProjection`), and has mean zero by Fubini,
`∫ q = ∫∫ h M = 0` (`integral_maxwellianProjection` with `MemSM.integrable`). The flux
defect is smooth and periodic (`MemSM.contDiff_fluxDefect`,
`IsPeriodicInPosition.isPeriodic_fluxDefect`), and `𝓛_ε q = −∇ₓ·𝒟_ε`
(`eq:basic-Leps-q-flux-defect`, `stationaryCorrectedOperator_maxwellianProjection`).
Then (D) follows from `√A + √B ≤ √2 √(A + B)` and the bridges of `Torus/L2NormIntegral` and
`Torus/SobolevBridges` between `torusL2Norm` and real integrals, with `C_b = √2 C_R`; (D')
squares (C), with `C_b = C_R²`.
`R ∈ 𝒮_M` is not needed.


**The weight premise.** Both targets carry the premise
`∀ u, IsCorrectedStationaryDensity b ε u → …`, right after `∀ ε, 0 < ε →`, inherited from (C):
the proof of `lem:resolvent` (i) divides by the normalized smooth solution `u_ε` of
`eq:stationary-approx` at the same `ε`, which the statement of `#macro-bounds` does not mention.
The premise is discharged by the roots' own hypotheses (Theorems 1.1 and 1.2 (a) quantify over
`u`) or by the existence of `u_ε`. The solution enters only as this weight, inside (C):
its smoothness and periodicity are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity is the proved
`IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem, the strong
maximum principle, elliptic regularity, or the existence or uniqueness of the solution.

**Ranges and constants.** Every constant is chosen before `ε`, `u`, `h` and `R`, and depends
only on `n` and `b`. The bounds hold for every `ε > 0`: the source has `0 < ε ≤ ε_b`, and no step
needs a bound on `ε`, since the bounds of `thm:stationary-bounds` behind (C) are uniform in `ε > 0`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- `√a + √b ≤ √2 √(a + b)` for `a, b ≥ 0`. -/
private theorem sqrt_add_sqrt_le_sqrt_two_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a + b) := by
  rw [← Real.sqrt_mul zero_le_two]
  refine Real.le_sqrt_of_sq_le ?_
  have h := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  calc (Real.sqrt a + Real.sqrt b) ^ 2
      = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * Real.sqrt a * Real.sqrt b := by ring
    _ = a + b + 2 * Real.sqrt a * Real.sqrt b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ 2 * (a + b) := by linarith

/-- The divergence form (C) of the resolvent estimate at `w = q = Π h` and `D = 𝒟_ε` (Step 2
of the proof of `lem:basic-stationary-macro-micro`, l.2345–2348), in real integrals:
`‖q‖_{H¹} ≤ (C_R/ε) ‖𝒟_ε‖_{L²}`. -/
private theorem exists_sqrt_integral_maxwellianProjection_sq_add_le (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
            + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
          C / ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) := by
  obtain ⟨C, hC, hdiv⟩ := exists_resolvent_estimate_of_eq_neg_divergence hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε u hu h R hh heq hmass hR => ?_⟩
  have hq := hh.contDiff_maxwellianProjection
  have hq_per : IsPeriodic (maxwellianProjection h) := hh.2.1.isPeriodic_maxwellianProjection
  -- `∫ q = ∫∫ h M = 0`, by Fubini.
  have hq0 : ∫ x, maxwellianProjection h x ∂torusVolume = 0 := by
    rw [integral_maxwellianProjection hh.integrable, hmass]
  exact hdiv ε hε u hu (maxwellianProjection h) (fluxDefect b ε h) hq hq_per hq0
    ((hh.contDiff_fluxDefect hb ε).of_le (by simp)) (hh.2.1.isPeriodic_fluxDefect hb_per ε)
    (stationaryCorrectedOperator_maxwellianProjection hb hb_div hh heq hR)

/-- **The macroscopic bounds `eq:basic-macro-resolvent`** (graph node
`lem:basic-stationary-macro-micro#macro-bounds`, l.2299–2306, proof l.2345–2348): for `n ≥ 2`
there is `C_b > 0`, depending only on `n` and `b`, such that for every `ε > 0`, every normalized
smooth solution `u` of `eq:stationary-approx` (the weight premise) and every `h ∈ 𝒮_M` and `R`
with `𝒯h − ε⁻¹Lh = −εR`, `∫∫ h M = 0` and `Π R = 0` (`eq:stationary-pair-hypotheses`,
l.2101–2108; `R ∈ 𝒮_M` is not needed), `‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ C_b ε⁻¹ ‖𝒟_ε‖_{L²}`, where
`q = Π h` and `𝒟_ε` is the flux defect of `eq:flux-defect`. -/
theorem exists_torusL2Norm_maxwellianProjection_add_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        torusL2Norm (maxwellianProjection h) + torusL2Norm (∇ (maxwellianProjection h)) ≤
          ENNReal.ofReal (C / ε) * torusL2Norm (fluxDefect b ε h) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_sqrt_integral_maxwellianProjection_sq_add_le hn hb hb_per hb_div
  refine ⟨Real.sqrt 2 * C, by positivity, fun ε hε u hu h R hh heq hmass hR => ?_⟩
  have hkey := hmain ε hε u hu h R hh heq hmass hR
  have hq := hh.contDiff_maxwellianProjection
  have hgq : Continuous (∇ (maxwellianProjection h)) := continuous_gradient (hq.of_le (by simp))
  have hD : Continuous (fluxDefect b ε h) := (hh.contDiff_fluxDefect hb ε).continuous
  have hA0 : 0 ≤ ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  have hB0 : 0 ≤ ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  -- The `torusL2Norm`s as real integrals.
  have e1 : torusL2Norm (maxwellianProjection h) =
      ENNReal.ofReal (Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)) :=
    eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_torus_of_continuous hq.continuous)
  rw [e1, torusL2Norm_eq_ofReal_sqrt_integral hgq, torusL2Norm_eq_ofReal_sqrt_integral hD,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (div_pos (mul_pos (Real.sqrt_pos.2 two_pos) hC) hε).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)
        + Real.sqrt (∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume)
      ≤ Real.sqrt 2 * Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
          + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) :=
        sqrt_add_sqrt_le_sqrt_two_mul_sqrt hA0 hB0
    _ ≤ Real.sqrt 2 * (C / ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)) :=
        mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * C / ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) := by
        ring

/-- **The macroscopic bounds, squared and in real integrals (D')** (graph node
`lem:basic-stationary-macro-micro#macro-bounds`, consumer form for `#micro-closure`,
`lem:stationary-flux-defect-estimate#xr-by-flux` and `prop:stationary-kinetic-stability`): for
`n ≥ 2` there is `C_b > 0`, depending only on `n` and `b`, such that for every `ε > 0`, every
normalized smooth solution `u` of `eq:stationary-approx` (the weight premise) and every pair as
in `exists_torusL2Norm_maxwellianProjection_add_le`,
`ε² (‖q‖²_{L²} + ‖∇ₓq‖²_{L²}) ≤ C_b ‖𝒟_ε‖²_{L²}`. -/
theorem exists_sq_mul_integral_maxwellianProjection_sq_add_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        ε ^ 2 * (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
            + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
          C * ∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_sqrt_integral_maxwellianProjection_sq_add_le hn hb hb_per hb_div
  refine ⟨C ^ 2, by positivity, fun ε hε u hu h R hh heq hmass hR => ?_⟩
  have hkey := hmain ε hε u hu h R hh heq hmass hR
  have hX0 : 0 ≤ ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
      + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume :=
    add_nonneg (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  have hF0 : 0 ≤ ∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  generalize ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
      + ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume = X at hkey hX0 ⊢
  generalize ∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume = F at hkey hF0 ⊢
  -- Square `√X ≤ (C/ε) √F`.
  have hsq : X ≤ (C / ε * Real.sqrt F) ^ 2 :=
    calc X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX0).symm
      _ ≤ (C / ε * Real.sqrt F) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkey 2
  calc ε ^ 2 * X ≤ ε ^ 2 * (C / ε * Real.sqrt F) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)
    _ = ε ^ 2 * (C ^ 2 / ε ^ 2) * F := by rw [mul_pow, div_pow, Real.sq_sqrt hF0]; ring
    _ = C ^ 2 * F := by rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]

end StationaryKFP
