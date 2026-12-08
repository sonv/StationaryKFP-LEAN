/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.SelectedLimit
import StationaryKFP.Approximation.KineticLimit
import StationaryKFP.Macroscopic.StationaryExistence

/-!
# The kinetic convergence

This module (source `main-ndim-projection.tex` at commit `1f1676f`) proves
`IsSelectedLimit.tendsto_weightedL2Norm_sub_localMaxwellian_mul`, graph node
`prop:kinetic-limit#convergence` (l.5004–5006) and the convergence part of the statement node
`prop:kinetic-limit` (`eq:intro-kinetic-convergence`, l.4961–4968): for every `u₀` with
`IsSelectedLimit b u₀ Du₀` and every family `ρ` of normalized stationary kinetic densities whose
centered profiles lie in `𝒮_M` (ruling R1), `ρ_ε → M_b u₀` in `L²(M_b⁻¹)` and the marginals
converge to `u₀` in `L²(𝕋ⁿ)` as `ε → 0⁺`. Route: the upper bounds `eq:intro-kinetic-upper`
(`Approximation/KineticLimit`) and the `L²` convergence of `Macroscopic/SelectedLimit`,
a library form of Theorem 1.3, never the frozen anchor.

The solutions `u_ε` that the proof uses come from `exists_isCorrectedStationaryDensity`, and `ρ`
enters only through `IsKineticStationaryDensity` and R1's `MemSM (centeredProfile b ρ)`. The route
is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality argument, the
Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route to `u_ε > 0`
(Kato's inequality, a nodal lemma, the Hopf lemma), elliptic regularity, a mollifier library or
outside code. The solution `u_ε` enters only through `IsCorrectedStationaryDensity b ε u`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **The kinetic convergence** (graph node `prop:kinetic-limit#convergence`, l.5004–5006, and with
it the convergence part of the statement node `prop:kinetic-limit`, `eq:intro-kinetic-convergence`,
l.4961–4968): for `n ≥ 2`, a selected limit `u₀` and every family `ρ` of normalized stationary
kinetic densities whose centered profiles lie in `𝒮_M` (ruling R1), `ρ_ε → M_b u₀` in
`L²(M_b⁻¹)` and the marginals `m_ε → u₀` in `L²(𝕋ⁿ)` as `ε → 0⁺`. Route (the source's,
l.5004–5005): `exists_weightedL2Norm_sub_localMaxwellian_mul_le_add` and
`exists_torusL2Norm_marginal_sub_le_add` (`eq:intro-kinetic-upper`, for `0 < ε ≤ ε₀`), whose
right-hand sides `Cε + ‖u_ε − u₀‖_{L²}` tend to `0` by
`IsSelectedLimit.tendsto_torusL2Norm_sub` (`u_ε → u₀` in `L²`, l.5004–5005); the solutions `u_ε`
that the source presupposes are taken from
`exists_isCorrectedStationaryDensity`. -/
theorem IsSelectedLimit.tendsto_weightedL2Norm_sub_localMaxwellian_mul (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n}
    (h₀ : IsSelectedLimit b u₀ Du₀) {ρ : ℝ → Vec n × Vec n → ℝ}
    (hρ : ∀ ε, 0 < ε → IsKineticStationaryDensity b ε (ρ ε) ∧ MemSM (centeredProfile b (ρ ε))) :
    Tendsto (fun ε => weightedL2Norm b (fun p => ρ ε p - localMaxwellian b p * u₀ p.1))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => torusL2Norm (fun x => marginal (ρ ε) x - u₀ x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₁, ε₁, -, hε₁, hK⟩ :=
    exists_weightedL2Norm_sub_localMaxwellian_mul_le_add hn hb hb_per hb_div
  obtain ⟨C₂, ε₂, -, hε₂, hM⟩ := exists_torusL2Norm_marginal_sub_le_add hn hb hb_per hb_div
  -- the solutions `u_ε` of `eq:intro-kinetic-upper`, from the existence theorem
  choose! v hv using fun ε (hε : 0 < ε) => exists_isCorrectedStationaryDensity hb hb_per hε
  have hL2 := (IsSelectedLimit.tendsto_torusL2Norm_sub hn hb hb_per hb_div h₀ hv).1
  have hu₀L2 : MemLp u₀ 2 torusVolume := h₀.1.1.2.2.1
  -- `ofReal (C ε) + ‖u_ε − u₀‖_{L²} → 0` (l.5004–5005)
  have hrhs : ∀ C : ℝ, Tendsto (fun ε => ENNReal.ofReal (C * ε) +
      torusL2Norm (fun x => v ε x - u₀ x)) (𝓝[>] 0) (𝓝 0) := fun C => by
    have h : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * ε)) (𝓝[>] 0) (𝓝 0) := by
      have h' : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_const_mul C).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [mul_zero] at this
      have := ENNReal.tendsto_ofReal h'
      rwa [ENNReal.ofReal_zero] at this
    simpa using h.add hL2
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrhs C₁)
    (Eventually.of_forall fun _ => zero_le) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrhs C₂)
    (Eventually.of_forall fun _ => zero_le) ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
    exact (hK ε hε.1 hε.2 (ρ ε) (v ε) (hρ ε hε.1).1 (hρ ε hε.1).2 (hv ε hε.1) u₀ hu₀L2).2.2
  · filter_upwards [Ioc_mem_nhdsGT hε₂] with ε hε
    exact (hM ε hε.1 hε.2 (ρ ε) (v ε) (hρ ε hε.1).1 (hρ ε hε.1).2 (hv ε hε.1)).2 u₀

end StationaryKFP
