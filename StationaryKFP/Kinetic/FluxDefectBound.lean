/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Kinetic.FluxDefectMoment
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.TransportMomentBound

/-!
# The flux-defect estimate before `x`-regularity

The conclusion `eq:flux-defect-before-xr` of Step 2 ("Transport term") of the proof of
`lem:stationary-flux-defect-estimate` in `main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:stationary-flux-defect-estimate#transport-term`, l.2889–2924, with `𝓜_R` defined in the
statement of the lemma, l.2812–2840). For a smooth `ℤⁿ`-periodic incompressible `b` there is a
constant `C_b ≥ 0` such that, for every `ε > 0` and every `h ∈ 𝒮_M` (`def:SM`, l.1592–1597) with
`𝒯h − ε⁻¹ L h = −ε R` (the first equation of `eq:stationary-pair-hypotheses`), the flux defect
`𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)` of `eq:flux-defect` (l.2117–2125, `fluxDefect`), with
`q = Π h` and `r = (I − Π) h`, satisfies
`‖𝒟_ε‖_{L²} ≤ C_b ε (‖∇ₓr‖_𝓗 + ‖r‖_𝓗) + ε² 𝓜_R`, where `𝓜_R = ‖∫ y R M dy‖_{L²}`.

The proof is the source's ("Combining this with `eq:flux-defect-moment-identity`", l.2911–2924):
the moment identity `𝒟_ε = −ε ∫ y 𝒯r M dy − ε² ∫ y R M dy` (`fluxDefect_eq_neg_moment`,
l.2879–2887), the triangle inequality in `L²(𝕋ⁿ)`, and the transport moment bound
`‖∫ y 𝒯r M dy‖_{L²} ≤ C_b (‖∇ₓr‖_𝓗 + ‖r‖_𝓗)`
(`torusL2Norm_integral_transportOperator_smul_le`) for `r ∈ 𝒮_M`
(`MemSM.sub_maxwellianProjection_fst`). The coefficient of `𝓜_R` is exactly `ε²`. The source
`R` needs no hypothesis: for `ε > 0` the equation determines it. The `𝓗` norms are integrals over
`gaussianPhaseMeasure`: `‖r‖²_𝓗 = ∫ r²` and `‖∇ₓr‖²_𝓗 = Σ_k ∫ (∂_{x_k} r)²`.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- **The flux-defect estimate before `x`-regularity** `eq:flux-defect-before-xr` (graph node
`lem:stationary-flux-defect-estimate#transport-term`; `main-ndim-projection.tex` l.2911–2924, with
`𝓜_R` from l.2815–2822): for a smooth `ℤⁿ`-periodic incompressible `b` there is `C_b ≥ 0`,
chosen before `ε`, `h` and `R`, such that for every `ε > 0` and every `h ∈ 𝒮_M` with
`𝒯h − ε⁻¹ L h = −ε R`,
`‖𝒟_ε‖_{L²} ≤ C_b ε (‖∇ₓr‖_𝓗 + ‖r‖_𝓗) + ε² ‖∫ y R M dy‖_{L²}`, where `r = (I − Π) h`. -/
theorem torusL2Norm_fluxDefect_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ h R : Vec n × Vec n → ℝ, MemSM h →
      (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        torusL2Norm (fluxDefect b ε h) ≤
          ENNReal.ofReal (C * ε
              * (Real.sqrt (∑ k, ∫ p, positionPartial k
                    (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2 ∂gaussianPhaseMeasure)
                + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)))
            + ENNReal.ofReal (ε ^ 2)
              * torusL2Norm (fun x => ∫ y, (R (x, y) * maxwellian y) • y) := by
  obtain ⟨C, hC0, hC⟩ := torusL2Norm_integral_transportOperator_smul_le hb hb_per hb_div
  refine ⟨C, hC0, fun ε hε h R hh heq => ?_⟩
  set Vr : Vec n → Vec n := fun x =>
    ∫ y, (transportOperator b (fun p => h p - maxwellianProjection h p.1) (x, y)
      * maxwellian y) • y
  set VR : Vec n → Vec n := fun x => ∫ y, (R (x, y) * maxwellian y) • y
  -- The moment identity `eq:flux-defect-moment-identity`.
  have hD : fluxDefect b ε h = (-ε) • Vr - ε ^ 2 • VR :=
    funext fun x => fluxDefect_eq_neg_moment hb hε hh heq x
  -- The transport moment bound for `r = (I − Π) h ∈ 𝒮_M`.
  have hVr := hC _ hh.sub_maxwellianProjection_fst
  have e₁ : ‖-ε‖ₑ = ENNReal.ofReal ε := by rw [enorm_neg, Real.enorm_eq_ofReal hε.le]
  have e₂ : ‖ε ^ 2‖ₑ = ENNReal.ofReal (ε ^ 2) := Real.enorm_eq_ofReal (by positivity)
  calc torusL2Norm (fluxDefect b ε h)
      = eLpNorm ((-ε) • Vr - ε ^ 2 • VR) 2 torusVolume := by rw [hD]; rfl
    _ ≤ eLpNorm ((-ε) • Vr) 2 torusVolume + eLpNorm (ε ^ 2 • VR) 2 torusVolume :=
        eLpNorm_sub_le one_le_two
    _ ≤ ‖-ε‖ₑ * eLpNorm Vr 2 torusVolume + ‖ε ^ 2‖ₑ * eLpNorm VR 2 torusVolume :=
        add_le_add eLpNorm_const_smul_le eLpNorm_const_smul_le
    _ = ENNReal.ofReal ε * torusL2Norm Vr + ENNReal.ofReal (ε ^ 2) * torusL2Norm VR := by
        rw [e₁, e₂]
        rfl
    _ ≤ _ := by
        refine add_le_add ((mul_le_mul_right hVr _).trans (le_of_eq ?_)) le_rfl
        rw [← ENNReal.ofReal_mul hε.le]
        congr 1
        ring

end StationaryKFP
