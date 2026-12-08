/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.H1Operators
import StationaryKFP.Macroscopic.ResolventEstimate
import StationaryKFP.Macroscopic.ResolventEstimateUnconditional
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.WeakEquation
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.Lattice
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Calculus.Composition
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# `lem:resolvent` on `H¹(𝕋ⁿ)`

Source `main-ndim-projection.tex` at commit `1f1676f`. Graph nodes `lem:resolvent` (conclusions
(i) on `V = {w ∈ H¹ : ∫ w = 0}` and (ii), l.1988–1999), `lem:resolvent#uniqueness` (l.2080–2088),
`#large-eps-estimate` (l.2084–2088), `#energy-identity` (l.2061–2069), `#gradient` (l.2060–2078),
`#weighted-poincare` (l.2012–2029) and `#weighted-L2` (l.2047–2058), and the route
`sec:intro.stationary-densities#approx-unique-via-resolvent` (l.232, through (ii)). The smooth
forms lifted are `exists_h1Norm_le_mul_hMinusOneNorm'`, `exists_resolvent_gradient_estimate'`,
`weakTransport_sub_mul_weakDiffusion_self_eq`, `exists_resolvent_weighted_poincare` and
`exists_resolvent_weighted_estimate`; (ii) replaces the smooth case
`eq_of_isCorrectedStationaryDensity_of_pos` (`Macroscopic/WeightedDirichlet`).

Each of (i), the energy identity, the gradient step, the weighted Poincaré step and the weighted
`L²` step is the `H¹` form of a proved smooth form, obtained as its limit along the approximants
of the density lemma (`IsPeriodicH1With.exists_tendsto_h1Norm_sub`) with the same
constants, chosen before `ε`, `u` and `w`; (ii), the uniqueness route and the large-`ε` estimate
follow from (i). This is ruling R6's route "smooth functions first, then one density lemma",
the approximation the source invokes at l.2068–2069; the graph edge to
`ext:sobolev-product-rule-H1` at `lem:resolvent#energy-identity` is replaced by the density lemma,
not consumed. The solution `u_ε` enters only through `IsCorrectedStationaryDensity b ε u`; its
positivity is `IsCorrectedStationaryDensity.pos` and its bounds are
`IsCorrectedStationaryDensity.exists_pos_le_and_le`. Nothing assumes the Krein–Rutman theorem,
the strong maximum principle, elliptic regularity, or the existence or uniqueness of `u_ε`: the
uniqueness route proves the uniqueness of the normalized solution from (ii), for signed solutions
too.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Shared private helpers -/

/-- A smooth periodic flow is essentially bounded. -/
private theorem memLp_top_flow {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : MemLp b ⊤ torusVolume :=
  hb_per.memLp_top hb.continuous

/-- The acceleration of a smooth periodic flow is essentially bounded. -/
private theorem memLp_top_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : MemLp (acceleration b) ⊤ torusVolume :=
  hb_per.isPeriodic_acceleration.memLp_top (continuous_acceleration (hb.of_le (by simp)))

/-- A smooth periodic function is an `H¹` pair with its classical gradient. -/
private theorem isPeriodicH1With_of_contDiff {v : Vec n → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_per : IsPeriodic v) : IsPeriodicH1With v (∇ v) :=
  isPeriodicH1With_gradient (hv.of_le (by simp)) hv_per

/-! ### Private helpers for the resolvent pairing -/

/-- Linearity of the resolvent pairing in the density, against an `H¹` test. -/
private theorem resolvent_pairing_sub {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (ε : ℝ) {w v : Vec n → ℝ} {Dw Dv : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (hv : IsPeriodicH1With v Dv) {φ : Vec n → ℝ}
    {Dφ : Vec n → Vec n} (hφ : IsPeriodicH1With φ Dφ) :
    weakTransport b (fun x => w x - v x) φ Dφ
        - ε * weakDiffusion b (fun x => w x - v x) (fun x => Dw x - Dv x) φ Dφ =
      (weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ)
        - (weakTransport b v φ Dφ - ε * weakDiffusion b v Dv φ Dφ) := by
  rw [weakTransport_sub_left (memLp_top_flow hb hb_per) hw.2.2.1 hv.2.2.1 φ hφ.2.2.2.1,
    weakDiffusion_sub_left (memLp_top_acceleration hb hb_per) hw.2.2.1 hw.2.2.2.1
      hv.2.2.1 hv.2.2.2.1 φ hφ.2.2.2.1]
  ring

/-- The `H⁻¹` norm of the resolvent pairing of `v_N − w` tends to `0` along an `H¹`-convergent
sequence of `H¹` pairs. -/
private theorem tendsto_hMinusOneNorm_resolvent_sub {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (ε : ℝ) {v : ℕ → Vec n → ℝ} {Dv : ℕ → Vec n → Vec n}
    {w : Vec n → ℝ} {Dw : Vec n → Vec n} (hv : ∀ N, IsPeriodicH1With (v N) (Dv N))
    (hw : IsPeriodicH1With w Dw)
    (hlim : Tendsto (fun N => h1Norm (fun x => v N x - w x) (fun x => Dv N x - Dw x)) atTop
      (𝓝 0)) :
    Tendsto (fun N => hMinusOneNorm (fun φ Dφ =>
      weakTransport b (fun x => v N x - w x) φ Dφ
        - ε * weakDiffusion b (fun x => v N x - w x) (fun x => Dv N x - Dw x) φ Dφ)) atTop
      (𝓝 0) := by
  have hbound := fun N => hMinusOneNorm_weakTransport_sub_mul_weakDiffusion_le hb hb_per ε
    ((hv N).sub hw)
  have h0 := (tendsto_torusL2Norm_of_tendsto_h1Norm hlim).1
  have hb_fin : eLpNorm b ⊤ torusVolume ≠ ⊤ := (memLp_top_flow hb hb_per).eLpNorm_ne_top
  have hc_fin : 1 + eLpNorm (acceleration b) ⊤ torusVolume ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (memLp_top_acceleration hb hb_per).eLpNorm_ne_top⟩
  have h1 := ENNReal.Tendsto.const_mul h0 (Or.inr hb_fin)
  have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hlim (Or.inr hc_fin))
    (Or.inr (enorm_ne_top (x := ε)))
  have h3 := h1.add h2
  simp only [mul_zero, add_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    hbound

/-! ### The targets -/

/-- **`lem:resolvent`, conclusion (i), on `V`** (graph node `lem:resolvent`,
`eq:limit-H1-resolvent`, statement l.1988–1997): there is `C_R > 0`, from `n` and `b` only, with
`‖w‖_{H¹} ≤ (C_R/ε) ‖𝓛_ε w‖_{H⁻¹}` for every `ε > 0` (the source has `0 < ε ≤ 1`) and every
`w ∈ V = {w ∈ H¹ : ∫ w = 0}`, for the weak pairing `⟨𝓛_ε w, φ⟩ = ⟨b·∇ₓw, φ⟩ − ε ⟨G w, φ⟩` of
`eq:weak-operators`. The `H¹` form of `exists_h1Norm_le_mul_hMinusOneNorm'`
(`Macroscopic/ResolventEstimateUnconditional`). Route: the approximants `v_N` (mean `0`), the
smooth form at `v_N`, `‖𝓛_ε v_N‖_{H⁻¹} ≤ ‖𝓛_ε w‖_{H⁻¹} + ‖𝓛_ε (v_N − w)‖_{H⁻¹}` (linearity on `H¹`
tests and subadditivity), the continuity bound, and `‖w‖_{H¹} ≤ ‖v_N‖_{H¹} + ‖w − v_N‖_{H¹}`; then
`N → ∞` in `ℝ≥0∞` (trivial when `‖𝓛_ε w‖_{H⁻¹} = ∞`). -/
theorem exists_h1Norm_le_mul_hMinusOneNorm_h1 (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ (w : Vec n → ℝ) (Dw : Vec n → Vec n), IsPeriodicH1With w Dw →
        ∫ x, w x ∂torusVolume = 0 →
        h1Norm w Dw ≤ ENNReal.ofReal (C / ε) *
          hMinusOneNorm (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ) := by
  obtain ⟨C, hC, hres⟩ := exists_h1Norm_le_mul_hMinusOneNorm' hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε w Dw hw hw0 => ?_⟩
  obtain ⟨v, hv, hv_per, hv_mean, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hw
  have hvH : ∀ N, IsPeriodicH1With (v N) (∇ (v N)) := fun N =>
    isPeriodicH1With_of_contDiff (hv N) (hv_per N)
  set L := hMinusOneNorm (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ)
  set e : ℕ → ℝ≥0∞ := fun N => hMinusOneNorm (fun φ Dφ =>
    weakTransport b (fun x => v N x - w x) φ Dφ
      - ε * weakDiffusion b (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x) φ Dφ)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_hMinusOneNorm_resolvent_sub hb hb_per ε hvH hw hv_lim
  have hstep : ∀ N, h1Norm w Dw ≤ ENNReal.ofReal (C / ε) * (L + e N) +
      h1Norm (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x) := by
    intro N
    have hsm := hres ε hε (v N) (hv N) (hv_per N) ((hv_mean N).trans hw0)
    have hle : hMinusOneNorm (fun φ Dφ => weakTransport b (v N) φ Dφ
        - ε * weakDiffusion b (v N) (∇ (v N)) φ Dφ) ≤ L + e N := by
      rw [hMinusOneNorm_congr (ℓ' := fun φ Dφ =>
        (weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ) +
          (weakTransport b (fun x => v N x - w x) φ Dφ
            - ε * weakDiffusion b (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x) φ Dφ))
        fun φ Dφ hφ => by rw [resolvent_pairing_sub hb hb_per ε (hvH N) hw hφ]; ring]
      exact hMinusOneNorm_add_le _ _
    have htri := h1Norm_add_le (v N) (fun x => w x - v N x) (∇ (v N))
      (fun x => Dw x - ∇ (v N) x)
    simp only [add_sub_cancel] at htri
    rw [h1Norm_sub_comm] at htri
    calc h1Norm w Dw ≤ _ := htri
      _ ≤ _ := by gcongr; exact hsm.trans (by gcongr)
  have hlim : Tendsto (fun N => ENNReal.ofReal (C / ε) * (L + e N) +
      h1Norm (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x)) atTop
        (𝓝 (ENNReal.ofReal (C / ε) * (L + 0) + 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add he) (Or.inr ENNReal.ofReal_ne_top)).add
      hv_lim
  rw [add_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hstep

/-- **`lem:resolvent`, conclusion (ii)** (graph nodes `lem:resolvent` and
`lem:resolvent#uniqueness`, statement l.1998–1999, proof l.2080–2088): for every `ε > 0`,
`eq:stationary-u` (l.1067–1072) has at most one solution in `H¹` with mass one. Two mass-one
`H¹` solutions of `𝓛_ε u = 0` in `H⁻¹` (written out: `⟨b·∇ₓu, φ⟩ = ε ⟨G u, φ⟩` for every `H¹`
test) agree almost everywhere on `ℝⁿ`, with their weak gradients. Route: `u₁ − u₂ ∈ V` is
annihilated by `𝓛_ε` (linearity), so (i) gives `‖u₁ − u₂‖_{H¹} = 0`; both components vanish a.e.
on the cell, and periodicity carries this to `ℝⁿ` (`ae_of_ae_torusVolume`). Since (i) holds for
every `ε > 0` with one constant, the case split of Step 3 is not needed and the edge to
`lem:resolvent#large-eps-estimate` is not consumed. -/
theorem ae_eq_of_weakTransport_eq_mul_weakDiffusion (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : Vec n → ℝ} {Du₁ Du₂ : Vec n → Vec n}
    (h₁ : IsPeriodicH1With u₁ Du₁) (h₂ : IsPeriodicH1With u₂ Du₂)
    (hm₁ : ∫ x, u₁ x ∂torusVolume = 1) (hm₂ : ∫ x, u₂ x ∂torusVolume = 1)
    (he₁ : ∀ φ Dφ, IsPeriodicH1With φ Dφ →
      weakTransport b u₁ φ Dφ = ε * weakDiffusion b u₁ Du₁ φ Dφ)
    (he₂ : ∀ φ Dφ, IsPeriodicH1With φ Dφ →
      weakTransport b u₂ φ Dφ = ε * weakDiffusion b u₂ Du₂ φ Dφ) :
    u₁ =ᵐ[volume] u₂ ∧ Du₁ =ᵐ[volume] Du₂ := by
  obtain ⟨C, -, hres⟩ := exists_h1Norm_le_mul_hMinusOneNorm_h1 hn hb hb_per hb_div
  have hmean : ∫ x, (u₁ x - u₂ x) ∂torusVolume = 0 := by
    rw [integral_sub (h₁.2.2.1.integrable one_le_two) (h₂.2.2.1.integrable one_le_two), hm₁,
      hm₂, sub_self]
  have hzero : hMinusOneNorm (fun φ Dφ => weakTransport b (fun x => u₁ x - u₂ x) φ Dφ
      - ε * weakDiffusion b (fun x => u₁ x - u₂ x) (fun x => Du₁ x - Du₂ x) φ Dφ) = 0 := by
    rw [hMinusOneNorm_congr (ℓ' := fun φ Dφ => 0 * weakTransport b u₁ φ Dφ)
      fun φ Dφ hφ => by
        rw [resolvent_pairing_sub hb hb_per ε h₁ h₂ hφ, he₁ φ Dφ hφ, he₂ φ Dφ hφ]
        ring,
      hMinusOneNorm_const_mul, enorm_zero, zero_mul]
  have h0 := hres ε hε _ _ (h₁.sub h₂) hmean
  rw [hzero, mul_zero, nonpos_iff_eq_zero] at h0
  have hL : torusL2Norm (fun x => u₁ x - u₂ x) = 0 :=
    le_antisymm ((torusL2Norm_le_h1Norm_left _ _).trans h0.le) zero_le
  have hDL : torusL2Norm (fun x => Du₁ x - Du₂ x) = 0 :=
    le_antisymm ((torusL2Norm_le_h1Norm_right _ _).trans h0.le) zero_le
  have hae1 : (fun x => u₁ x - u₂ x) =ᵐ[torusVolume] 0 := (eLpNorm_eq_zero_iff two_ne_zero).1 hL
  have hae2 : (fun x => Du₁ x - Du₂ x) =ᵐ[torusVolume] 0 :=
    (eLpNorm_eq_zero_iff two_ne_zero).1 hDL
  refine ⟨ae_of_ae_torusVolume (P := fun x => u₁ x = u₂ x)
    (fun z x => by rw [h₁.1 z x, h₂.1 z x]) ?_, ae_of_ae_torusVolume (P := fun x => Du₁ x = Du₂ x)
    (fun z x => by rw [h₁.2.1 z x, h₂.2.1 z x]) ?_⟩
  · filter_upwards [hae1] with x hx
    exact sub_eq_zero.1 hx
  · filter_upwards [hae2] with x hx
    exact sub_eq_zero.1 hx

/-- **Uniqueness of the normalized solution through (ii)** (graph node
`sec:intro.stationary-densities#approx-unique-via-resolvent`, a route of `#approx-unique`;
statement l.232, proof source `lem:resolvent` (ii), l.1998–1999): for every `ε > 0`, two
normalized smooth periodic solutions of `eq:stationary-approx` (`IsCorrectedStationaryDensity`,
possibly signed: no positivity of `u₁` or `u₂` is assumed) are equal. Each is an `H¹` solution
of `eq:stationary-u` with mass one (`isPeriodicH1With_gradient`, and
`weakTransport_eq_mul_weakDiffusion` of `Macroscopic/WeakEquation`, the routine integration by
parts of the node's edge to `eq:Leps-def`), so (ii) gives `u₁ = u₂` almost everywhere, hence
everywhere, both being continuous (`Continuous.ae_eq_iff_eq`). Through (i), the proof uses the
positive normalized solution at the same `ε` as the weight of `lem:resolvent`
(`exists_isCorrectedStationaryDensity` and the Kato–Hopf route), as the source's proof of (i)
does. `IsCorrectedStationaryDensity.unique` has the same conclusion by the Kato–Hopf route
(positivity first); this target checks the source's own argument through (ii). -/
theorem IsCorrectedStationaryDensity.eq_of_resolvent (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : Vec n → ℝ} (h₁ : IsCorrectedStationaryDensity b ε u₁)
    (h₂ : IsCorrectedStationaryDensity b ε u₂) : u₁ = u₂ := by
  have hae := (ae_eq_of_weakTransport_eq_mul_weakDiffusion hn hb hb_per hb_div hε
    (isPeriodicH1With_of_contDiff h₁.1 h₁.2.1) (isPeriodicH1With_of_contDiff h₂.1 h₂.2.1)
    h₁.2.2.2 h₂.2.2.2 (fun _ _ hφ => weakTransport_eq_mul_weakDiffusion hb hb_per hb_div h₁ hφ)
    (fun _ _ hφ => weakTransport_eq_mul_weakDiffusion hb hb_per hb_div h₂ hφ)).1
  exact (Continuous.ae_eq_iff_eq volume h₁.1.continuous h₂.1.continuous).1 hae

/-- **The large-`ε` estimate** (graph node `lem:resolvent#large-eps-estimate`, l.2084–2088): for
a fixed `ε > 1`, every normalized solution `u_ε` of `eq:stationary-approx` is smooth and bounded
above and below by positive constants (which may depend on `ε`), and there is `C(ε) > 0` with
`‖w‖_{H¹} ≤ (C(ε)/ε) ‖𝓛_ε w‖_{H⁻¹}` for every `w ∈ V`. Route: `hu.1` and
`IsCorrectedStationaryDensity.exists_pos_le_and_le`; the estimate is (i) at this `ε`, whose
constant is in fact uniform. A corollary target, which states the node with the source's own
quantifier order (`∀ ε > 1 ∃ C(ε)`). -/
theorem exists_h1Norm_le_mul_hMinusOneNorm_of_one_lt (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {ε : ℝ} (hε : 1 < ε) :
    (∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ContDiff ℝ ∞ u ∧ ∃ lo hi : ℝ, 0 < lo ∧ ∀ x, lo ≤ u x ∧ u x ≤ hi) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec n → ℝ) (Dw : Vec n → Vec n), IsPeriodicH1With w Dw →
      ∫ x, w x ∂torusVolume = 0 →
      h1Norm w Dw ≤ ENNReal.ofReal (C / ε) *
        hMinusOneNorm (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ) := by
  have hε0 : 0 < ε := one_pos.trans hε
  refine ⟨fun u hu => ⟨hu.1, hu.exists_pos_le_and_le hb hb_per hε0⟩, ?_⟩
  obtain ⟨C, hC, hres⟩ := exists_h1Norm_le_mul_hMinusOneNorm_h1 hn hb hb_per hb_div
  exact ⟨C, hC, hres ε hε0⟩

/-- **The energy identity on `H¹`** (graph node `lem:resolvent#energy-identity`, l.2061–2069):
for every real `ε` and `w ∈ H¹(𝕋ⁿ)`, `⟨b·∇ₓw, w⟩ = 0` and
`⟨𝓛_ε w, w⟩ = ε ‖∇ₓw‖²_{L²} − (ε/2) ∫ (∇ₓ·c) w²`, in the weak pairing. The `H¹` form of
`weakTransport_sub_mul_weakDiffusion_self_eq` (`Macroscopic/ResolventEstimate`, whose third
conjunct, the classical pairing, has no `H¹` meaning). This is the "approximation" of
l.2068–2069. Route: the smooth form at the approximants, and the continuity of the two weak
pairings and of `∫ |∇v_N|²`, `∫ (∇ₓ·c) v_N²` (`Torus/H1Limits`); `∇·b = 0` enters through the
smooth form. -/
theorem IsPeriodicH1With.weakTransport_sub_mul_weakDiffusion_self_eq {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    {w : Vec n → ℝ} {Dw : Vec n → Vec n} (hw : IsPeriodicH1With w Dw) :
    weakTransport b w w Dw = 0 ∧
      weakTransport b w w Dw - ε * weakDiffusion b w Dw w Dw =
        ε * ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume
          - ε / 2 * ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume := by
  obtain ⟨v, hv, hv_per, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hw
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  have hsm := fun N =>
    StationaryKFP.weakTransport_sub_mul_weakDiffusion_self_eq hb hb_per hb_div ε (hv N) (hv_per N)
  have hT := tendsto_weakTransport_of_tendsto_torusL2Norm (memLp_top_flow hb hb_per)
    hw.2.2.1 hw.2.2.2.1 h0 h1 v w
  have hD := tendsto_weakDiffusion_of_tendsto_torusL2Norm
    (memLp_top_acceleration hb hb_per) hw.2.2.1 hw.2.2.2.1 hw.2.2.2.1 h0 h1 h1 v w
  have hG := tendsto_integral_norm_sq_of_tendsto_torusL2Norm hw.2.2.2.1 h1
  have hdivc : MemLp (divergence (acceleration b)) ⊤ torusVolume :=
    (isPeriodic_divergence hb_per.isPeriodic_acceleration).memLp_top
      (continuous_divergence ((contDiff_acceleration hb).of_le (by simp)))
  have hC := tendsto_integral_mul_mul_of_tendsto_torusL2Norm hdivc hw.2.2.1 hw.2.2.1 h0 h0
  simp only [mul_assoc, ← sq] at hC
  refine ⟨tendsto_nhds_unique hT ?_, tendsto_nhds_unique (hT.sub (hD.const_mul ε)) ?_⟩
  · simp only [fun N => (hsm N).1]
    exact tendsto_const_nhds
  · simp only [fun N => (hsm N).2.1]
    exact (hG.const_mul ε).sub (hC.const_mul (ε / 2))

/-- The shifted bound: along the approximants, `S + δ_N` bounds the classical pairings of
`𝓛_ε v_N` with smooth periodic tests, with `δ_N → 0`. -/
private theorem exists_tendsto_shift {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (ε : ℝ) {v : ℕ → Vec n → ℝ} {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hv : ∀ N, ContDiff ℝ ∞ (v N)) (hv_per : ∀ N, IsPeriodic (v N))
    (hw : IsPeriodicH1With w Dw)
    (hlim : Tendsto (fun N => h1Norm (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x)) atTop
      (𝓝 0)) {S : ℝ}
    (hS : ∀ (θ : Vec n → ℝ) (Dθ : Vec n → Vec n), IsPeriodicH1With θ Dθ →
      |weakTransport b w θ Dθ - ε * weakDiffusion b w Dw θ Dθ| ≤
        S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖Dθ x‖ ^ 2 ∂torusVolume)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ N, ∀ θ : Vec n → ℝ, ContDiff ℝ ∞ θ → IsPeriodic θ →
      |∫ x, θ x * stationaryCorrectedOperator b ε (v N) x ∂torusVolume| ≤
        (S + δ N) * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume) := by
  have hvH : ∀ N, IsPeriodicH1With (v N) (∇ (v N)) := fun N =>
    isPeriodicH1With_of_contDiff (hv N) (hv_per N)
  set e : ℕ → ℝ≥0∞ := fun N => hMinusOneNorm (fun φ Dφ =>
    weakTransport b (fun x => v N x - w x) φ Dφ
      - ε * weakDiffusion b (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x) φ Dφ)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_hMinusOneNorm_resolvent_sub hb hb_per ε hvH hw hlim
  have he_fin : ∀ N, e N ≠ ⊤ := by
    intro N
    have hd := (hvH N).sub hw
    refine ne_top_of_le_ne_top ?_
      (hMinusOneNorm_weakTransport_sub_mul_weakDiffusion_le hb hb_per ε hd)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (memLp_top_flow hb hb_per).eLpNorm_ne_top
      hd.2.2.1.eLpNorm_ne_top, ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
          (memLp_top_acceleration hb hb_per).eLpNorm_ne_top⟩)
            (h1Norm_ne_top hd.2.2.1 hd.2.2.2.1))⟩
  refine ⟨fun N => (e N).toReal, ?_, fun N θ hθ hθ_per => ?_⟩
  · have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    rw [ENNReal.toReal_zero] at h
    exact h
  · have hθH := isPeriodicH1With_of_contDiff hθ hθ_per
    have hbridge := weakTransport_sub_mul_weakDiffusion_eq_integral hb hb_per ε (hv N)
      (hv_per N) (hθ.of_le (by simp)) hθ_per
    have hsplit := resolvent_pairing_sub hb hb_per ε (hvH N) hw hθH
    have hdual := abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le
      (ℓ := fun φ Dφ => weakTransport b (fun x => v N x - w x) φ Dφ
        - ε * weakDiffusion b (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x) φ Dφ)
      (fun c φ Dφ => by rw [weakTransport_const_mul, weakDiffusion_const_mul]; ring)
      ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (he_fin N)).ge hθH
    have hnorm : (h1Norm θ (∇ θ)).toReal =
        Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume) := by
      rw [h1Norm_eq_ofReal_sqrt_integral hθH.2.2.1 hθH.2.2.2.1,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hnorm] at hdual
    rw [← hbridge]
    calc |weakTransport b (v N) θ (∇ θ) - ε * weakDiffusion b (v N) (∇ (v N)) θ (∇ θ)|
        = |(weakTransport b w θ (∇ θ) - ε * weakDiffusion b w Dw θ (∇ θ)) +
            (weakTransport b (fun x => v N x - w x) θ (∇ θ)
              - ε * weakDiffusion b (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x) θ
                (∇ θ))| := by rw [hsplit]; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (hS θ (∇ θ) hθH) hdual
      _ = _ := by ring

/-- **Step 2 on `H¹`: the gradient** (graph node `lem:resolvent#gradient`, l.2060–2078): with
`s = S/ε`, `‖w‖²_{H¹} ≤ A_b ‖w‖²_{L²} + s ‖w‖_{H¹} ≤ A_b C_2² s² + ½ ‖w‖²_{H¹} + ½ s²` and
`‖w‖_{H¹} ≤ C_R s`, `C_R = (2 A_b C_2² + 1)^{1/2}` (l.2078), for every `ε > 0`, `w ∈ V` and every
real `S` that bounds the weak pairing of `𝓛_ε w` with every `H¹` test (the source's
`‖𝓛_ε w‖_{H⁻¹}` is one). The `H¹` form of `exists_resolvent_gradient_estimate'`, with the same
`A` and `C₂`. Route: for the approximants, `S + δ_N` bounds the pairings of `𝓛_ε v_N` with smooth
tests (the weak–classical bridge `weakTransport_sub_mul_weakDiffusion_eq_integral`, linearity, the
continuity bound and the duality `abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le`), with `δ_N → 0`;
apply the smooth form and let `N → ∞` in the three real inequalities. -/
theorem exists_resolvent_gradient_estimate_h1 (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ A C₂ : ℝ, 0 ≤ A ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ (w : Vec n → ℝ) (Dw : Vec n → Vec n), IsPeriodicH1With w Dw →
        ∫ x, w x ∂torusVolume = 0 →
      ∀ S : ℝ, (∀ (θ : Vec n → ℝ) (Dθ : Vec n → Vec n), IsPeriodicH1With θ Dθ →
          |weakTransport b w θ Dθ - ε * weakDiffusion b w Dw θ Dθ| ≤
            S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖Dθ x‖ ^ 2 ∂torusVolume)) →
        ∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume ≤
            A * ∫ x, w x ^ 2 ∂torusVolume
              + S / ε * Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume) ∧
          A * ∫ x, w x ^ 2 ∂torusVolume
              + S / ε * Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume) ≤
            A * C₂ ^ 2 * (S / ε) ^ 2
              + (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume) / 2
              + (S / ε) ^ 2 / 2 ∧
          Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume) ≤
            Real.sqrt (2 * A * C₂ ^ 2 + 1) / ε * S := by
  obtain ⟨A, C₂, hA, hC₂, hsm⟩ := exists_resolvent_gradient_estimate' hn hb hb_per hb_div
  refine ⟨A, C₂, hA, hC₂, fun ε hε w Dw hw hw0 S hS => ?_⟩
  obtain ⟨v, hv, hv_per, hv_mean, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hw
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  obtain ⟨δ, hδ, hshift⟩ := exists_tendsto_shift hb hb_per ε hv hv_per hw hv_lim hS
  have hN := fun N => hsm ε hε (v N) (hv N) (hv_per N) ((hv_mean N).trans hw0) (S + δ N)
    (hshift N)
  have hW := tendsto_integral_sq_of_tendsto_torusL2Norm hw.2.2.1 h0
  have hG := tendsto_integral_norm_sq_of_tendsto_torusL2Norm hw.2.2.2.1 h1
  have hSN : Tendsto (fun N => S + δ N) atTop (𝓝 S) := by
    simpa using (tendsto_const_nhds (x := S)).add hδ
  have hH := hW.add hG
  have hs := hSN.div_const ε
  refine ⟨le_of_tendsto_of_tendsto' hH ((tendsto_const_nhds.mul hW).add (hs.mul hH.sqrt))
      fun N => (hN N).1,
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul hW).add (hs.mul hH.sqrt))
      (((tendsto_const_nhds.mul (hs.pow 2)).add (hH.div_const 2)).add ((hs.pow 2).div_const 2))
      fun N => (hN N).2.1,
    le_of_tendsto_of_tendsto' hH.sqrt (tendsto_const_nhds.mul hSN) fun N => (hN N).2.2⟩

/-- The weight `1/u` of a normalized solution: smooth, periodic, and its gradient. -/
private theorem inv_weight {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) :
    ContDiff ℝ ∞ (fun x => (u x)⁻¹) ∧ IsPeriodic (fun x => (u x)⁻¹) ∧
      ∀ x, ∇ (fun y => (u y)⁻¹) x = -((u x ^ 2)⁻¹) • ∇ u x := by
  have hpos := fun x => hu.pos hb hb_per hε x
  refine ⟨hu.1.inv fun x => (hpos x).ne', fun z x => by simp only [hu.2.1 z x], fun x => ?_⟩
  rw [gradient_comp (Φ := fun t : ℝ => t⁻¹) (differentiableAt_inv (hpos x).ne')
    ((hu.1.differentiable (by simp)) x), deriv_inv]

/-- The product rule for `∇ (v / u)`. -/
private theorem gradient_div_eq {u v : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (hpos : ∀ x, 0 < u x)
    (hv : ContDiff ℝ ∞ v) (x : Vec n) :
    ∇ (fun y => v y / u y) x = (u x)⁻¹ • ∇ v x + v x • ∇ (fun y => (u y)⁻¹) x := by
  have hψ : DifferentiableAt ℝ (fun y => (u y)⁻¹) x :=
    ((hu.inv fun y => (hpos y).ne').differentiable (by simp)) x
  have hvd : DifferentiableAt ℝ v x := (hv.differentiable (by simp)) x
  have e : (fun y => v y / u y) = (fun y => (u y)⁻¹) * v := by
    funext y
    simp [div_eq_inv_mul]
  ext i
  rw [e, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, gradient_apply, gradient_apply,
    gradient_apply, fderiv_mul hψ hvd]
  simp [smul_eq_mul]

/-- The limits of the weighted quantities along the approximants: `θ = w/u ∈ H¹` with its weak
gradient, and the convergence of `∫ (v_N/u)²`, `∫ |∇(v_N/u)|²` and `∫ u |∇(v_N/u)|²`. -/
private theorem weighted_limits {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) {v : ℕ → Vec n → ℝ} (hv : ∀ N, ContDiff ℝ ∞ (v N))
    (hlim : Tendsto (fun N => h1Norm (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x)) atTop
      (𝓝 0)) :
    IsPeriodicH1With (fun x => w x / u x)
        (fun x => (1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x) ∧
      Tendsto (fun N => ∫ x, (v N x / u x) ^ 2 ∂torusVolume) atTop
        (𝓝 (∫ x, (w x / u x) ^ 2 ∂torusVolume)) ∧
      Tendsto (fun N => ∫ x, ‖∇ (fun y => v N y / u y) x‖ ^ 2 ∂torusVolume) atTop
        (𝓝 (∫ x, ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume)) ∧
      Tendsto (fun N => ∫ x, u x * ‖∇ (fun y => v N y / u y) x‖ ^ 2 ∂torusVolume) atTop
        (𝓝 (∫ x, u x * ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume)) := by
  have hpos := fun x => hu.pos hb hb_per hε x
  obtain ⟨hψ, hψ_per, hgψ⟩ := inv_weight hb hb_per hε hu
  set ψ : Vec n → ℝ := fun x => (u x)⁻¹ with hψdef
  -- `θ ∈ H¹`
  have hθeq : (fun x => w x / u x) = fun x => ψ x * w x := by
    funext x
    simp [hψdef, div_eq_inv_mul]
  have hDθeq : (fun x => (1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x) =
      fun x => ψ x • Dw x + w x • ∇ ψ x := by
    funext x
    rw [hgψ x, hψdef]
    module
  have hθ : IsPeriodicH1With (fun x => w x / u x)
      (fun x => (1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x) := by
    rw [hθeq, hDθeq]
    exact IsPeriodicH1With.contDiff_mul hw hψ hψ_per
  -- the products converge in `H¹`
  have hK : 2 * (eLpNorm ψ ⊤ torusVolume + eLpNorm (∇ ψ) ⊤ torusVolume) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
      ⟨(hψ_per.memLp_top hψ.continuous).eLpNorm_ne_top,
        ((isPeriodic_gradient hψ_per).memLp_top
          (continuous_gradient (hψ.of_le (by simp)))).eLpNorm_ne_top⟩)
  have hprod : Tendsto (fun N => h1Norm (fun x => ψ x * (v N x - w x))
      (fun x => ψ x • (∇ (v N) x - Dw x) + (v N x - w x) • ∇ ψ x)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hlim (Or.inr hK)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun N => h1Norm_mul_le _ _
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hprod
  have e0 : ∀ N, (fun x => ψ x * (v N x - w x)) = fun x => v N x / u x - w x / u x := by
    intro N
    funext x
    simp only [hψdef]
    ring
  have e1 : ∀ N, (fun x => ψ x • (∇ (v N) x - Dw x) + (v N x - w x) • ∇ ψ x) =
      fun x => ∇ (fun y => v N y / u y) x - ((1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x) := by
    intro N
    funext x
    rw [gradient_div_eq hu.1 hpos (hv N) x, hgψ x, hψdef]
    module
  simp only [e0] at h0
  simp only [e1] at h1
  refine ⟨hθ, tendsto_integral_sq_of_tendsto_torusL2Norm hθ.2.2.1 h0,
    tendsto_integral_norm_sq_of_tendsto_torusL2Norm hθ.2.2.2.1 h1, ?_⟩
  have h := tendsto_integral_mul_inner_of_tendsto_torusL2Norm
    (hu.2.1.memLp_top hu.1.continuous) hθ.2.2.2.1 hθ.2.2.2.1 h1 h1
  simpa only [real_inner_self_eq_norm_sq] using h

/-- **The substitution `w = u_ε θ` on `H¹`** (graph node `lem:resolvent#weighted-poincare`,
`eq:q-weighted-poincare`, l.2012–2029): for every `ε > 0`, the normalized solution `u = u_ε` and
`w ∈ V`, `θ = w/u ∈ H¹(𝕋ⁿ)` with weak gradient `(1/u) Dw − (w/u²) ∇u`, `∫ θ u = ∫ w = 0`, and
`‖w‖_{L²} + ‖θ‖_{H¹} ≤ C_b ‖∇ₓθ‖_{L²(u dx)}`, with `C_b` from `n` and `b` only. The `H¹` form of
`exists_resolvent_weighted_poincare` (`Macroscopic/ResolventEstimate`), with the same constant.
Route: `ψ = 1/u` is smooth and periodic (`u > 0`, `IsCorrectedStationaryDensity.pos`), the
multiplier rule `IsPeriodicH1With.contDiff_mul` gives `θ = ψ w ∈ H¹` with gradient `ψ Dw + w ∇ψ`,
`∇ψ = −u⁻² ∇u` (`gradient_comp`); the inequality is the limit of the smooth form at the
approximants, since `∇(v_N/u) → (1/u) Dw − (w/u²) ∇u` in `L²` by `h1Norm_mul_le`. -/
theorem exists_resolvent_weighted_poincare_h1 (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ (w : Vec n → ℝ) (Dw : Vec n → Vec n), IsPeriodicH1With w Dw →
        ∫ x, w x ∂torusVolume = 0 →
        IsPeriodicH1With (fun x => w x / u x)
            (fun x => (1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x) ∧
        ∫ x, w x / u x * u x ∂torusVolume = 0 ∧
        Real.sqrt (∫ x, w x ^ 2 ∂torusVolume)
            + Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
              + ∫ x, ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume) ≤
          C * Real.sqrt
            (∫ x, u x * ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume) := by
  obtain ⟨C, hC, hsm⟩ := exists_resolvent_weighted_poincare hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε u hu w Dw hw hw0 => ?_⟩
  obtain ⟨v, hv, hv_per, hv_mean, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hw
  obtain ⟨hθ, hL1, hL2, hL3⟩ := weighted_limits hb hb_per hε hu hw hv hv_lim
  have hW := tendsto_integral_sq_of_tendsto_torusL2Norm hw.2.2.1
    (tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim).1
  have hpos := fun x => hu.pos hb hb_per hε x
  refine ⟨hθ, ?_, le_of_tendsto_of_tendsto' (hW.sqrt.add (hL1.add hL2).sqrt)
    (tendsto_const_nhds.mul hL3.sqrt) fun N =>
      (hsm ε hε u hu (v N) (hv N) (hv_per N) ((hv_mean N).trans hw0)).2.2⟩
  simp_rw [div_mul_cancel₀ _ (hpos _).ne']
  exact hw0

/-- **Step 1 on `H¹`: the weighted `L²` bound** (graph node `lem:resolvent#weighted-L2`,
`eq:Leps-resolvent-Hminus1`, l.2047–2058): with `θ = w/u_ε` and its weak gradient
`Dθ = (1/u) Dw − (w/u²) ∇u`, `ε ‖Dθ‖²_{L²(u)} ≤ S ‖θ‖_{H¹} ≤ C S ‖Dθ‖_{L²(u)}` and
`‖w‖_{L²} ≤ C S/ε`, for every `ε > 0`, `w ∈ V` and every real `S` that bounds the weak pairing of
`𝓛_ε w` with every `H¹` test. The `H¹` form of `exists_resolvent_weighted_estimate`
(`Macroscopic/ResolventEstimate`), with the same constant. Route: as for the gradient step (the
shifted bound `S + δ_N` at the approximants), with the convergence of `∇(v_N/u)` of the previous
target; or directly from the previous target and the `H¹` Dirichlet identity of
`Macroscopic/WeightedDirichletH1`. -/
theorem exists_resolvent_weighted_estimate_h1 (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ (w : Vec n → ℝ) (Dw : Vec n → Vec n), IsPeriodicH1With w Dw →
        ∫ x, w x ∂torusVolume = 0 →
      ∀ S : ℝ, (∀ (θ : Vec n → ℝ) (Dθ : Vec n → Vec n), IsPeriodicH1With θ Dθ →
          |weakTransport b w θ Dθ - ε * weakDiffusion b w Dw θ Dθ| ≤
            S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖Dθ x‖ ^ 2 ∂torusVolume)) →
        ε * ∫ x, u x * ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume ≤
            S * Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
              + ∫ x, ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume) ∧
          S * Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
              + ∫ x, ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume) ≤
            C * S * Real.sqrt
              (∫ x, u x * ‖(1 / u x) • Dw x - (w x / u x ^ 2) • ∇ u x‖ ^ 2 ∂torusVolume) ∧
          Real.sqrt (∫ x, w x ^ 2 ∂torusVolume) ≤ C / ε * S := by
  obtain ⟨C, hC, hsm⟩ := exists_resolvent_weighted_estimate hn hb hb_per hb_div
  refine ⟨C, hC, fun ε hε u hu w Dw hw hw0 S hS => ?_⟩
  obtain ⟨v, hv, hv_per, hv_mean, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hw
  obtain ⟨-, hL1, hL2, hL3⟩ := weighted_limits hb hb_per hε hu hw hv hv_lim
  have hW := tendsto_integral_sq_of_tendsto_torusL2Norm hw.2.2.1
    (tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim).1
  obtain ⟨δ, hδ, hshift⟩ := exists_tendsto_shift hb hb_per ε hv hv_per hw hv_lim hS
  have hN := fun N => hsm ε hε u hu (v N) (hv N) (hv_per N) ((hv_mean N).trans hw0) (S + δ N)
    (hshift N)
  have hSN : Tendsto (fun N => S + δ N) atTop (𝓝 S) := by
    simpa using (tendsto_const_nhds (x := S)).add hδ
  exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hL3) (hSN.mul (hL1.add hL2).sqrt)
      fun N => (hN N).1,
    le_of_tendsto_of_tendsto' (hSN.mul (hL1.add hL2).sqrt)
      ((tendsto_const_nhds.mul hSN).mul hL3.sqrt) fun N => (hN N).2.1,
    le_of_tendsto_of_tendsto' hW.sqrt (tendsto_const_nhds.mul hSN) fun N => (hN N).2.2⟩

end StationaryKFP
