/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
public import StationaryKFP.Macroscopic.CorrectedFlux
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.H1Operators
import StationaryKFP.Macroscopic.EnergyIdentity
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.Bounded
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# `eq:Leps-dirichlet-identity` on `H¹(𝕋ⁿ)`

Source `main-ndim-projection.tex` at commit `1f1676f`. Graph node
`eq:Leps-dirichlet-identity` (l.2033–2046), for `θ ∈ H¹(𝕋ⁿ)`: the flux identity
`F u θ − ε ∇ₓ(u θ) = θ J − ε u Dθ`, the divergence form of `𝓛_ε(u θ)` in `H⁻¹`, and
`⟨𝓛_ε(u θ), θ⟩ = −∫ J·(θ Dθ) + ε ∫ u |Dθ|² = ε ∫ u |Dθ|²` for a periodic solution `u`. The
three targets are the `H¹` forms of `correctedFlux_mul`,
`integral_mul_stationaryCorrectedOperator_mul_eq_add` and
`integral_mul_stationaryCorrectedOperator_mul` (`Macroscopic/WeightedDirichlet`). The first two
are proved directly, by the smooth multiplier rule and algebra under the integrals; the third is a
limit: the vanishing of `∫ J·(θ Dθ)` is the limit along the density lemma of the smooth
`integral_inner_gradient_mul_self`; the graph edge to `ext:sobolev-product-rule-H1` is replaced
by the density lemma (ruling R6; the source's approximation, l.2068–2069), not
consumed. No positivity or normalization of `u` is used. Nothing assumes the Krein–Rutman
theorem, the strong maximum principle or elliptic regularity.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Shared private helpers -/

/-- The inner product of two `L²` vector fields is integrable on the cell. -/
private theorem integrable_inner_of_memLp {F G : Vec n → Vec n} (hF : MemLp F 2 torusVolume)
    (hG : MemLp G 2 torusVolume) : Integrable (fun x => ⟪F x, G x⟫) torusVolume := by
  have h : Integrable (fun x => ‖F x‖ * ‖G x‖) torusVolume := hF.norm.integrable_mul hG.norm
  refine h.mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- A continuous periodic function is essentially bounded. -/
private theorem memLp_top_of_continuous_periodic {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : Continuous f) (hf_per : IsPeriodic f) : MemLp f ⊤ torusVolume :=
  hf_per.memLp_top hf

/-! ### The weighted Dirichlet identity on `H¹` -/

/-! The `H¹` forms of three theorems of `Macroscopic/WeightedDirichlet`. -/

/-- **`eq:Leps-dirichlet-identity` on `H¹`, the first two clauses** (graph node
`eq:Leps-dirichlet-identity`, l.2033–2038): for a smooth periodic `u` and `θ ∈ H¹(𝕋ⁿ)`, `u θ ∈ H¹`
with weak gradient `u Dθ + θ ∇u`; the flux identity `F u θ − ε ∇ₓ(u θ) = θ J − ε u Dθ` with
`J = F u − ε ∇ₓu` (`correctedFlux`) and `∇ₓ(u θ) = u Dθ + θ ∇u`; and `𝓛_ε(u θ)` is the divergence
of this field in `H⁻¹`: `⟨𝓛_ε(u θ), φ⟩ = −∫ (θ J − ε u Dθ)·Dφ` for every `H¹` test `φ` and every
real `ε`. The `H¹` form of `correctedFlux_mul`. Route: the multiplier rule, then algebra under
the integrals (all integrands are integrable: `u`, `∇u`, `b`, `c` are bounded, `θ, Dθ, Dφ ∈ L²`). -/
theorem weakTransport_sub_mul_weakDiffusion_mul_eq_neg_integral_inner {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u) {θ : Vec n → ℝ} {Dθ : Vec n → Vec n}
    (hθ : IsPeriodicH1With θ Dθ) :
    IsPeriodicH1With (fun x => u x * θ x) (fun x => u x • Dθ x + θ x • ∇ u x) ∧
    (∀ x, (u x * θ x) • correctedDrift b ε x - ε • (u x • Dθ x + θ x • ∇ u x) =
      θ x • correctedFlux b ε u x - (ε * u x) • Dθ x) ∧
    ∀ (φ : Vec n → ℝ) (Dφ : Vec n → Vec n), IsPeriodicH1With φ Dφ →
      weakTransport b (fun x => u x * θ x) φ Dφ
          - ε * weakDiffusion b (fun x => u x * θ x) (fun x => u x • Dθ x + θ x • ∇ u x) φ Dφ =
        -∫ x, ⟪θ x • correctedFlux b ε u x - (ε * u x) • Dθ x, Dφ x⟫ ∂torusVolume := by
  have hprod := IsPeriodicH1With.contDiff_mul hθ hu hu_per
  have hflux : ∀ x, (u x * θ x) • correctedDrift b ε x - ε • (u x • Dθ x + θ x • ∇ u x) =
      θ x • correctedFlux b ε u x - (ε * u x) • Dθ x := by
    intro x
    simp only [correctedFlux, correctedDrift]
    module
  refine ⟨hprod, hflux, fun φ Dφ hφ => ?_⟩
  have hb_top : MemLp b ⊤ torusVolume := memLp_top_of_continuous_periodic hb.continuous hb_per
  have hc_top : MemLp (acceleration b) ⊤ torusVolume :=
    memLp_top_of_continuous_periodic (continuous_acceleration (hb.of_le (by simp)))
      hb_per.isPeriodic_acceleration
  have hA : Integrable (fun x => (u x * θ x) * ⟪b x, Dφ x⟫) torusVolume := by
    have h := integrable_inner_of_memLp (hprod.2.2.1.smul hb_top) hφ.2.2.2.1
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [real_inner_smul_left]
  have hB : Integrable (fun x => ⟪(u x • Dθ x + θ x • ∇ u x) + (u x * θ x) • acceleration b x,
      Dφ x⟫) torusVolume :=
    integrable_inner_of_memLp (hprod.2.2.2.1.add (hprod.2.2.1.smul hc_top)) hφ.2.2.2.1
  have key : ∀ x, (u x * θ x) * ⟪b x, Dφ x⟫ - ε * ⟪(u x • Dθ x + θ x • ∇ u x)
      + (u x * θ x) • acceleration b x, Dφ x⟫ =
        ⟪θ x • correctedFlux b ε u x - (ε * u x) • Dθ x, Dφ x⟫ := by
    intro x
    rw [← hflux x]
    simp only [correctedDrift, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  show -∫ x, (u x * θ x) * ⟪b x, Dφ x⟫ ∂torusVolume - ε * -∫ x, ⟪(u x • Dθ x + θ x • ∇ u x)
      + (u x * θ x) • acceleration b x, Dφ x⟫ ∂torusVolume = _
  rw [← integral_congr_ae (ae_of_all _ key), integral_sub hA (hB.const_mul ε),
    integral_const_mul]
  ring

/-- **`eq:Leps-dirichlet-identity` on `H¹`, the first equality** (graph node
`eq:Leps-dirichlet-identity`, l.2040–2043): for a smooth periodic `u`, `θ ∈ H¹(𝕋ⁿ)` and every real
`ε`, `⟨𝓛_ε(u θ), θ⟩ = −∫ J·(θ Dθ) + ε ∫ u |Dθ|²`, where `θ Dθ` is the weak gradient of `θ²/2`
(`ext:sobolev-product-rule-H1`, `Torus/H1ProductRule`). The `H¹` form of
`integral_mul_stationaryCorrectedOperator_mul_eq_add`. Route: the previous target with `φ = θ`,
and `⟪θ J − ε u Dθ, Dθ⟫ = ⟪J, θ Dθ⟫ − ε u |Dθ|²`. -/
theorem weakTransport_sub_mul_weakDiffusion_mul_self_eq_add {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u) {θ : Vec n → ℝ} {Dθ : Vec n → Vec n}
    (hθ : IsPeriodicH1With θ Dθ) :
    weakTransport b (fun x => u x * θ x) θ Dθ
        - ε * weakDiffusion b (fun x => u x * θ x) (fun x => u x • Dθ x + θ x • ∇ u x) θ Dθ =
      -(∫ x, ⟪correctedFlux b ε u x, θ x • Dθ x⟫ ∂torusVolume)
        + ε * ∫ x, u x * ‖Dθ x‖ ^ 2 ∂torusVolume := by
  rw [(weakTransport_sub_mul_weakDiffusion_mul_eq_neg_integral_inner hb hb_per ε hu hu_per
    hθ).2.2 θ Dθ hθ]
  have hJ : MemLp (correctedFlux b ε u) ⊤ torusVolume :=
    memLp_top_of_continuous_periodic (contDiff_correctedFlux hb ε hu).continuous
      (isPeriodic_correctedFlux hb_per ε hu_per)
  have hu_top : MemLp u ⊤ torusVolume := memLp_top_of_continuous_periodic hu.continuous hu_per
  have hX : Integrable (fun x => ⟪correctedFlux b ε u x, θ x • Dθ x⟫) torusVolume := by
    have h := integrable_inner_of_memLp (hθ.2.2.1.smul hJ) hθ.2.2.2.1
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [real_inner_smul_right, real_inner_comm]
  have hY : Integrable (fun x => u x * ‖Dθ x‖ ^ 2) torusVolume := by
    have h := integrable_inner_of_memLp (hu_top.smul hθ.2.2.2.1) hθ.2.2.2.1
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [real_inner_smul_left]
  have key : ∀ x, ⟪θ x • correctedFlux b ε u x - (ε * u x) • Dθ x, Dθ x⟫ =
      ⟪correctedFlux b ε u x, θ x • Dθ x⟫ - ε * (u x * ‖Dθ x‖ ^ 2) := by
    intro x
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [integral_congr_ae (ae_of_all _ key), integral_sub hX (hY.const_mul ε), integral_const_mul]
  ring

/-- **`eq:Leps-dirichlet-identity` on `H¹`** (graph node `eq:Leps-dirichlet-identity`,
l.2040–2046): for a smooth periodic solution `u` of `𝓛_ε u = 0` (`J` divergence-free,
`lem:resolvent#stationary-flux`), `θ ∈ H¹(𝕋ⁿ)` and every real `ε`,
`⟨𝓛_ε(u θ), θ⟩ = ε ∫ u |Dθ|²`. The `H¹` form of `integral_mul_stationaryCorrectedOperator_mul`.
No positivity or normalization of `u` is used. Route: the previous target and `∫ ⟪J, θ Dθ⟫ = 0`, the
limit along the approximants of the density lemma `IsPeriodicH1With.exists_tendsto_h1Norm_sub` of
the smooth `∫ ⟪J, ∇v⟫ v = ½ ∫ ⟪J, ∇(v²)⟫ = 0` (`integral_inner_gradient_mul_self` with the smooth
periodic divergence-free field `J`, `divergence_correctedFlux`). -/
theorem weakTransport_sub_mul_weakDiffusion_mul_self_eq {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u)
    (heq : ∀ x, stationaryCorrectedOperator b ε u x = 0) {θ : Vec n → ℝ}
    {Dθ : Vec n → Vec n} (hθ : IsPeriodicH1With θ Dθ) :
    weakTransport b (fun x => u x * θ x) θ Dθ
        - ε * weakDiffusion b (fun x => u x * θ x) (fun x => u x • Dθ x + θ x • ∇ u x) θ Dθ =
      ε * ∫ x, u x * ‖Dθ x‖ ^ 2 ∂torusVolume := by
  rw [weakTransport_sub_mul_weakDiffusion_mul_self_eq_add hb hb_per ε hu hu_per hθ]
  set J := correctedFlux b ε u
  have hJ : ContDiff ℝ ∞ J := contDiff_correctedFlux hb ε hu
  have hJ_per : IsPeriodic J := isPeriodic_correctedFlux hb_per ε hu_per
  have hJ_div : ∀ x, divergence J x = 0 := fun x => by
    rw [divergence_correctedFlux hb ε hu x, heq x]
  -- `∫ ⟪J, θ Dθ⟫ = -⟨J·∇θ, θ⟩ = 0`, by density
  obtain ⟨v, hv, hv_per, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hθ
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  have hT := tendsto_weakTransport_of_tendsto_torusL2Norm
    (memLp_top_of_continuous_periodic hJ.continuous hJ_per) hθ.2.2.1 hθ.2.2.2.1 h0 h1 v θ
  have hsm : ∀ N, weakTransport J (v N) (v N) (∇ (v N)) = 0 := by
    intro N
    have h := (integral_inner_gradient_mul_self hJ hJ_per hJ_div (hv N) (hv_per N))
    show -∫ x, v N x * ⟪J x, ∇ (v N) x⟫ ∂torusVolume = 0
    rw [h.2, mul_zero] at h
    simp only [mul_comm (v N _)]
    rw [h.1, neg_zero]
  simp only [hsm] at hT
  have h0' : weakTransport J θ θ Dθ = 0 := tendsto_nhds_unique hT tendsto_const_nhds
  have hX : ∫ x, ⟪J x, θ x • Dθ x⟫ ∂torusVolume = 0 := by
    have e : ∀ x, ⟪J x, θ x • Dθ x⟫ = θ x * ⟪J x, Dθ x⟫ := fun x => real_inner_smul_right _ _ _
    rw [integral_congr_ae (ae_of_all _ e)]
    have h0'' : -∫ x, θ x * ⟪J x, Dθ x⟫ ∂torusVolume = 0 := h0'
    linarith
  rw [hX, neg_zero, zero_add]

end StationaryKFP
