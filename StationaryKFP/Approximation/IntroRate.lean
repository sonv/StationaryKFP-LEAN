/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.LimitCorrectorRate
import StationaryKFP.Approximation.KineticLimit
import StationaryKFP.Torus.H1Limits

/-!
# Theorem 1.4 in the library: the rate and the transport corrector

This module formalizes Theorem `thm:intro-rate` of `main-ndim-projection.tex`
(commit `1f1676f`; statement l.561–577, proof l.5079–5088):

- `exists_weightedL2Norm_sub_le_of_isTransportCorrector` (graph node
  `thm:intro-rate#kinetic-upper`, l.572–575, proof l.5081–5085): under the corrector condition,
  `‖u_ε − u₀‖_{L²} ≤ ‖u_ε − u₀‖_{H¹} = O(ε)` and
  `‖ρ_ε − M_b u₀‖_{L²(M_b⁻¹)} ≤ C_b ε + ‖u_ε − u₀‖_{L²} = O(ε)`, the source's chain, from the `←`
  of `prop:macroscopic-rate#equivalence`, `‖·‖_{L²} ≤ ‖·‖_{H¹}` and the kinetic upper
  bound `prop:kinetic-limit#kinetic-upper`, with the smaller of the two thresholds;
- `rate_iff_exists_isTransportCorrector`, the library form of the root `thm:intro-rate`. Its
  statement is the frozen statement of `thm_intro_rate_v1`
  (`StationaryKFP/Frozen/RateIffTransportCorrector.lean`) as a Lean expression, with the frozen
  binders in the frozen order, under rulings R1, R2 and R3; the registered provider is one
  application of it. The equivalence is the criterion of `Macroscopic/LimitCorrectorRate`, the
  kinetic rate is the previous theorem, and sharpness is the lower bound
  `prop:kinetic-limit#lower-bound` of `Approximation/KineticLimit`, which needs no corrector.

The route is ruling R6's "Theorem 1.4 without citing Theorem 1.3": every citation of Theorem
`thm:selected-stationary-limit` on the root's path is discharged by the premises on `u₀`
(`IsFirstIntegral b u₀ Du₀`, `∫ u₀ = 1` and `MemLp u₀ 2 torusVolume`, the parts of the frozen
premise `IsSelectedLimit b u₀ Du₀` that the proofs use) or by the rate hypothesis itself; nothing
here assumes Theorem 1.3, the convergence `u_ε → u₀`, `𝔎_b(ε) → 0`, or any frozen anchor. The
solution `u_ε` enters only through `IsCorrectedStationaryDensity b ε (u ε)`, and `ρ_ε` only through
`IsKineticStationaryDensity b ε (ρ ε)` and `MemSM (centeredProfile b (ρ ε))` (ruling R1). Inside
the proofs of `Macroscopic/LimitCorrectorRate` and `Approximation/KineticLimit`, the existence
theorem `exists_isCorrectedStationaryDensity` (the positive solution at the same `ε`) enters only
through (i) of `lem:resolvent` (directly, and through (ii)) and the library form of Theorem 1.2.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **The kinetic rate under the corrector condition** (graph node `thm:intro-rate#kinetic-upper`,
l.572–575, proof l.5081–5085): for `n ≥ 2`, a first integral `u₀ ∈ 𝓘_b` with mass one, a family
`u` of normalized solutions of `eq:stationary-approx`, a transport corrector `χ ∈ H¹` and a family
`ρ` of normalized stationary kinetic densities whose centered profiles lie in `𝒮_M` (ruling R1),
as `ε → 0⁺` (ruling R3): `‖u_ε − u₀‖_{L²} ≤ ‖u_ε − u₀‖_{H¹} = O(ε)` (l.5081–5083), and
`‖ρ_ε − M_b u₀‖_{L²(M_b⁻¹)} ≤ C_b ε + ‖u_ε − u₀‖_{L²} = O(ε)` (l.5084–5085); the constants may
depend on the corrector. Route: `←` of `exists_h1Norm_sub_le_iff_exists_isTransportCorrector`,
`torusL2Norm_le_h1Norm_left`, and `exists_weightedL2Norm_sub_localMaxwellian_mul_le_add`, with
the minimum of the two thresholds (implicit in the source). -/
theorem exists_weightedL2Norm_sub_le_of_isTransportCorrector (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (hu₀ : IsFirstIntegral b u₀ Du₀)
    (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1) {u : ℝ → Vec n → ℝ}
    (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε))
    (hχ : ∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b u₀ Du₀ χ)
    {ρ : ℝ → Vec n × Vec n → ℝ}
    (hρ : ∀ ε, 0 < ε → IsKineticStationaryDensity b ε (ρ ε) ∧ MemSM (centeredProfile b (ρ ε))) :
    (∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
        torusL2Norm (fun x => u ε x - u₀ x) ≤
            h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ∧
          h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ≤
            ENNReal.ofReal (C * ε)) ∧
      ∃ C₀ C : ℝ, 0 < C₀ ∧ ∀ᶠ ε in 𝓝[>] 0,
        weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1) ≤
            ENNReal.ofReal (C₀ * ε) + torusL2Norm (fun x => u ε x - u₀ x) ∧
          ENNReal.ofReal (C₀ * ε) + torusL2Norm (fun x => u ε x - u₀ x) ≤
            ENNReal.ofReal (C * ε) := by
  -- the macroscopic rate from the criterion, and `‖·‖_{L²} ≤ ‖·‖_{H¹}`
  obtain ⟨C₁, hC₁⟩ := (exists_h1Norm_sub_le_iff_exists_isTransportCorrector hn hb hb_per hb_div
    hu₀ hu₀_mass hu).2 hχ
  have hH1 : ∀ᶠ ε in 𝓝[>] 0,
      torusL2Norm (fun x => u ε x - u₀ x) ≤
          h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ∧
        h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ≤
          ENNReal.ofReal (C₁ * ε) := by
    filter_upwards [hC₁] with ε hε
    exact ⟨torusL2Norm_le_h1Norm_left _ _, hε⟩
  refine ⟨⟨C₁, hH1⟩, ?_⟩
  -- the kinetic upper bound, below the smaller of the two thresholds
  obtain ⟨C₂, ε₀, hC₂, hε₀, hK⟩ :=
    exists_weightedL2Norm_sub_localMaxwellian_mul_le_add hn hb hb_per hb_div
  refine ⟨C₂, C₂ + max C₁ 0, hC₂, ?_⟩
  filter_upwards [hH1, Ioc_mem_nhdsGT hε₀] with ε hε hεI
  have hpos : 0 < ε := hεI.1
  refine ⟨(hK ε hpos hεI.2 (ρ ε) (u ε) (hρ ε hpos).1 (hρ ε hpos).2 (hu ε hpos) u₀
    hu₀.1.2.2.1).2.2, ?_⟩
  calc ENNReal.ofReal (C₂ * ε) + torusL2Norm (fun x => u ε x - u₀ x)
      ≤ ENNReal.ofReal (C₂ * ε) + ENNReal.ofReal (max C₁ 0 * ε) := by
        gcongr
        exact (hε.1.trans hε.2).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le))
    _ = ENNReal.ofReal ((C₂ + max C₁ 0) * ε) := by
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg hC₂.le hpos.le)
          (mul_nonneg (le_max_right _ _) hpos.le)]

/-- **Theorem `thm:intro-rate` (Theorem 1.4), the library form** (graph node `thm:intro-rate`,
l.561–577, proof l.5079–5088): with `u₀` a selected limit, `‖u_ε − u₀‖_{H¹} = O(ε)` if and only if
the transport corrector equation `b·∇ₓχ = Gu₀` has a solution `χ ∈ H¹(𝕋ⁿ)` in `H⁻¹`; under this
condition `‖ρ_ε − M_b u₀‖_{L²(M_b⁻¹)} = O(ε)`, and the rate is sharp whenever `b` is non-constant.
The type is the frozen statement of `thm_intro_rate_v1`
(`StationaryKFP/Frozen/RateIffTransportCorrector.lean`) as a Lean expression, with the frozen
binders in the frozen order, under rulings R1, R2 and R3; the registered provider
`StationaryKFP.Provider.rate_iff_transport_corrector` is one application of this theorem. Route
(R6, "Theorem 1.4 without citing Theorem 1.3"): the equivalence is
`exists_h1Norm_sub_le_iff_exists_isTransportCorrector` at `hu₀.1` and `hu₀.2.1` (l.5080); the
kinetic rate is `exists_weightedL2Norm_sub_le_of_isTransportCorrector` (l.5081–5085); sharpness is
`exists_ofReal_mul_add_le_weightedL2Norm_sub_localMaxwellian_mul` with `c'' ε ≤ c'' (ε + ‖u_ε −
u₀‖_{L²})` (l.5086–5087), which needs no corrector. -/
theorem rate_iff_exists_isTransportCorrector (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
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
            weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1))) := by
  refine ⟨exists_h1Norm_sub_le_iff_exists_isTransportCorrector hn hb hb_per hb_div hu₀.1
    hu₀.2.1 hu, fun hχ ρ hρ => ⟨?_, fun hnc => ?_⟩⟩
  · -- the kinetic rate: the previous theorem
    obtain ⟨_, C, -, hK⟩ := (exists_weightedL2Norm_sub_le_of_isTransportCorrector hn hb hb_per
      hb_div hu₀.1 hu₀.2.1 hu hχ hρ).2
    exact ⟨C, hK.mono fun _ h => h.1.trans h.2⟩
  · -- sharpness: the kinetic lower bound, `c'' ε ≤ c'' (ε + ‖u_ε − u₀‖_{L²})`; no corrector is used
    obtain ⟨c, Cq, ε₀, hc, hCq, hε₀, hlow⟩ :=
      exists_ofReal_mul_add_le_weightedL2Norm_sub_localMaxwellian_mul hn hb hb_per hb_div hnc
    have hc'' : 0 < min 1 c / (2 + Cq / c) := div_pos (lt_min one_pos hc) (by positivity)
    refine ⟨min 1 c / (2 + Cq / c), hc'', ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    have h := (hlow ε hε.1 hε.2 (ρ ε) (u ε) (hρ ε hε.1).1 (hρ ε hε.1).2 (hu ε hε.1) u₀
      hu₀.1.1.2.2.1).2.2.2.2
    calc ENNReal.ofReal (min 1 c / (2 + Cq / c) * ε)
        = ENNReal.ofReal (min 1 c / (2 + Cq / c)) * ENNReal.ofReal ε :=
          ENNReal.ofReal_mul hc''.le
      _ ≤ ENNReal.ofReal (min 1 c / (2 + Cq / c)) *
          (ENNReal.ofReal ε + torusL2Norm (fun x => u ε x - u₀ x)) := by
          gcongr
          exact le_self_add
      _ ≤ _ := h

end StationaryKFP
