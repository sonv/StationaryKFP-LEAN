/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Macroscopic.SelectedLimit
import StationaryKFP.Macroscopic.LimitCorrectorRate
import StationaryKFP.Macroscopic.StationaryExistence
import StationaryKFP.Macroscopic.WeakEquation
import StationaryKFP.Torus.H1Basics
import StationaryKFP.Torus.H1ProductRule
import StationaryKFP.Torus.H1Operators
import StationaryKFP.Torus.OperatorBounds
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.Lattice

/-!
# The remaining parts of Theorem 1.4's nodes on the macroscopic side

Source `main-ndim-projection.tex` at commit `1f1676f`: the parts of the nodes of Theorem 1.4 that
`Macroscopic/LimitCorrectorRate` does not state, for every `u₀` with `IsSelectedLimit b u₀ Du₀`,
by the source's own arguments. Two of them, `𝔎_b(ε) → 0` and the lower bound, need Theorem 1.3's
convergence; the third is the middle term of `eq:rate-explicit-lower`:
* `IsSelectedLimit.tendsto_competitor_inv_mul_sub`,
  `IsCorrectedStationaryDensity.competitor_sq_eq_add_le` and
  `IsSelectedLimit.exists_tendsto_competitor`: graph node `thm:limit-corrector-rate#converse-bound`
  (l.4783–4807) and the claim `𝔎_b(ε) → 0` of the statement node `thm:limit-corrector-rate`
  (l.4691), in competitor form (no definition of `𝔎_b`): the competitor
  `χ_ε = e_ε/ε` of `eq:rate-functional`, the chain `eq:rate-explicit-lower` with its middle term
  and `C_G = 1 + ‖c‖_{L^∞}`, and `𝔎_b(ε) → 0`, along every family of normalized solutions and with
  no family premise;
* `IsSelectedLimit.exists_mul_le_torusL2Norm_sub`: graph node `prop:macroscopic-rate#lower-bound`
  (statement l.4914–4919, proof l.4928–4942) and the lower bound of the statement node
  `prop:macroscopic-rate`.

They use Theorem 1.3 through its library forms in `Macroscopic/SelectedLimit`, never through the
frozen anchor, and `Macroscopic/LimitCorrectorRate`. The family-free form of `𝔎_b(ε) → 0` takes
the solutions `u_ε` that the source presupposes from `exists_isCorrectedStationaryDensity`.
No `H⁻¹` duality argument is used.


The route is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality
argument, the Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route
(the proof that `u_ε > 0`), elliptic regularity, a mollifier library or outside code. The solution
`u_ε` enters only through `IsCorrectedStationaryDensity b ε u`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **`𝔎_b(ε) → 0`, in competitor form** (graph node `thm:limit-corrector-rate#converse-bound`,
its last part, l.4805–4807, and with it the same claim of the statement node
`thm:limit-corrector-rate`, l.4691): for every selected limit `u₀` and every family `u` of
normalized solutions, the competitor `χ_ε = e_ε/ε` (`e_ε = u_ε − u₀`) is admissible in
`eq:rate-functional` (it lies in `V`) for every `ε > 0`, and its competitor value
`(‖Gu₀ − b·∇ₓχ_ε‖²_{H⁻¹} + ε² ‖χ_ε‖²_{H¹})^{1/2}`, which bounds `𝔎_b(ε)` from above, tends to `0` as
`ε → 0⁺`, with no definition of `𝔎_b`. With the existence of a family this gives
`𝔎_b(ε) → 0`; `IsSelectedLimit.exists_tendsto_competitor` below states it with no family premise.
Route (the source's, l.4805–4807): `exists_competitor_le_mul_h1Norm_sub`
(`eq:rate-explicit-lower`: the value is at most `(C_G² + 1)^{1/2} ‖e_ε‖_{H¹}`) and
`IsSelectedLimit.tendsto_h1Norm_sub` ("the strong `H¹` convergence in Theorem 1.3 was proved
independently of any quantitative rate"). -/
theorem IsSelectedLimit.tendsto_competitor_inv_mul_sub (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (h₀ : IsSelectedLimit b u₀ Du₀)
    {u : ℝ → Vec n → ℝ} (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    (∀ ε, 0 < ε →
      IsPeriodicH1With (fun x => ε⁻¹ * (u ε x - u₀ x)) (fun x => ε⁻¹ • (∇ (u ε) x - Du₀ x)) ∧
        ∫ x, ε⁻¹ * (u ε x - u₀ x) ∂torusVolume = 0) ∧
    Tendsto (fun ε => (hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ -
          weakTransport b (fun x => ε⁻¹ * (u ε x - u₀ x)) φ Dφ) ^ 2 +
        ENNReal.ofReal (ε ^ 2) *
          h1Norm (fun x => ε⁻¹ * (u ε x - u₀ x)) (fun x => ε⁻¹ • (∇ (u ε) x - Du₀ x)) ^ 2) ^
          (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨CG, -, hcomp⟩ := exists_competitor_le_mul_h1Norm_sub hb hb_per hb_div
  have hH1 := (IsSelectedLimit.tendsto_h1Norm_sub hn hb hb_per hb_div h₀ hu).2.2.2.2.2
  refine ⟨fun ε hε => (hcomp ε hε (u ε) (hu ε hε) u₀ Du₀ h₀.1 h₀.2.1).1, ?_⟩
  -- `eq:rate-explicit-lower` and the strong `H¹` convergence of Theorem 1.3 (l.4805–4807)
  have hup := ENNReal.Tendsto.const_mul hH1
    (Or.inr (ENNReal.ofReal_ne_top (r := Real.sqrt (CG ^ 2 + 1))))
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hcomp ε hε (u ε) (hu ε hε) u₀ Du₀ h₀.1 h₀.2.1).2.2.2

/-- **`eq:rate-explicit-lower` with its middle term** (graph node
`thm:limit-corrector-rate#converse-bound`, l.4790–4804): for every `ε > 0`, every normalized
solution `u` at `ε` and every first integral `u₀ ∈ 𝓘_b` with mass one, the competitor value of
`χ_ε = e_ε/ε` satisfies
`‖Gu₀ − b·∇ₓχ_ε‖²_{H⁻¹} + ε² ‖χ_ε‖²_{H¹} = ‖Ge_ε‖²_{H⁻¹} + ‖e_ε‖²_{H¹} ≤ (C_G² + 1) ‖e_ε‖²_{H¹}`
(l.4790–4801), with `C_G = 1 + ‖c‖_{L^∞}` the constant of `eq:rate-operator-bounds`
(`hMinusOneNorm_weakDiffusion_le`), so that `k_b = (C_G² + 1)^{−1/2}` (l.4803–4804). The first
expression is the competitor value whose square bounds `𝔎_b(ε)²` from above. Route:
`exists_competitor_le_mul_h1Norm_sub` for `Gu₀ − b·∇ₓχ_ε = −Ge_ε`, `hMinusOneNorm_congr`,
`hMinusOneNorm_const_mul`, `h1Norm_const_mul` and `hMinusOneNorm_weakDiffusion_le`. -/
theorem IsCorrectedStationaryDensity.competitor_sq_eq_add_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (hu₀ : IsFirstIntegral b u₀ Du₀)
    (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1) :
    hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ -
          weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ) ^ 2 +
        ENNReal.ofReal (ε ^ 2) *
          h1Norm (fun x => ε⁻¹ * (u x - u₀ x)) (fun x => ε⁻¹ • (∇ u x - Du₀ x)) ^ 2 =
      hMinusOneNorm (weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x)) ^ 2 +
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 ∧
    hMinusOneNorm (weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x)) ^ 2 +
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 ≤
      ((1 + eLpNorm (acceleration b) ⊤ torusVolume) ^ 2 + 1) *
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 := by
  obtain ⟨_, -, hM6⟩ := exists_competitor_le_mul_h1Norm_sub hb hb_per hb_div
  obtain ⟨-, hG, -, -⟩ := hM6 ε hε u hu u₀ Du₀ hu₀ hu₀_mass
  have huH : IsPeriodicH1With u (∇ u) := IsCorrectedStationaryDensity.isPeriodicH1With hu
  -- `Gu₀ − b·∇ₓχ_ε = −Ge_ε` (l.4790–4794)
  have hA : hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ -
        weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ) =
      hMinusOneNorm (weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x)) := by
    rw [hMinusOneNorm_congr (ℓ' := fun φ Dφ => (-1 : ℝ) *
        weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) φ Dφ)
      fun φ Dφ hφ => by rw [hG φ Dφ hφ]; ring,
      hMinusOneNorm_const_mul, enorm_neg, enorm_one, one_mul]
  -- `ε χ_ε = e_ε`, so `ε² ‖χ_ε‖²_{H¹} = ‖e_ε‖²_{H¹}`
  have hN : ENNReal.ofReal (ε ^ 2) *
      h1Norm (fun x => ε⁻¹ * (u x - u₀ x)) (fun x => ε⁻¹ • (∇ u x - Du₀ x)) ^ 2 =
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 := by
    rw [h1Norm_const_mul (ε⁻¹) (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x),
      Real.enorm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, ← mul_assoc,
      ← ENNReal.ofReal_pow (inv_nonneg.2 hε.le), ← ENNReal.ofReal_mul (sq_nonneg ε),
      ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, ENNReal.ofReal_one, one_mul]
  refine ⟨by rw [hA, hN], ?_⟩
  -- `‖Ge_ε‖_{H⁻¹} ≤ C_G ‖e_ε‖_{H¹}` (`eq:rate-operator-bounds`, l.4796–4801)
  have hB := hMinusOneNorm_weakDiffusion_le hb hb_per (huH.sub hu₀.1)
  calc hMinusOneNorm (weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x)) ^ 2 +
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2
      ≤ ((1 + eLpNorm (acceleration b) ⊤ torusVolume) *
            h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x)) ^ 2 +
          h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 := by gcongr
    _ = ((1 + eLpNorm (acceleration b) ⊤ torusVolume) ^ 2 + 1) *
          h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 := by
        rw [mul_pow, add_mul, one_mul]

/-- **`𝔎_b(ε) → 0` in competitor form, with no family premise** (graph node
`thm:limit-corrector-rate#converse-bound`, its last part, l.4805–4807, and with it the same claim
of the statement node `thm:limit-corrector-rate`, l.4691): for every selected limit `u₀` there are
competitors `χ_ε ∈ V` (`ε > 0`) of `eq:rate-functional` whose values
`(‖Gu₀ − b·∇ₓχ_ε‖²_{H⁻¹} + ε² ‖χ_ε‖²_{H¹})^{1/2}`, each an upper bound of `𝔎_b(ε)`, tend to `0`
as `ε → 0⁺`; hence `𝔎_b(ε) → 0`, a statement about `b` and `u₀` alone. Route: a family `u` of
normalized solutions from `exists_isCorrectedStationaryDensity` (`choose!`; the source
presupposes the solutions `u_ε`), and `IsSelectedLimit.tendsto_competitor_inv_mul_sub`
at `χ_ε = e_ε/ε`. -/
theorem IsSelectedLimit.exists_tendsto_competitor (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (h₀ : IsSelectedLimit b u₀ Du₀) :
    ∃ χ : ℝ → Vec n → ℝ, ∃ Dχ : ℝ → Vec n → Vec n,
      (∀ ε, 0 < ε → IsPeriodicH1With (χ ε) (Dχ ε) ∧ ∫ x, χ ε x ∂torusVolume = 0) ∧
      Tendsto (fun ε => (hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ -
            weakTransport b (χ ε) φ Dφ) ^ 2 +
          ENNReal.ofReal (ε ^ 2) * h1Norm (χ ε) (Dχ ε) ^ 2) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  -- the solutions `u_ε` that the source presupposes, from the existence theorem
  have hex : ∀ ε, 0 < ε → ∃ v, IsCorrectedStationaryDensity b ε v :=
    fun ε hε => exists_isCorrectedStationaryDensity hb hb_per hε
  choose! u hu using hex
  obtain ⟨h1, h2⟩ := IsSelectedLimit.tendsto_competitor_inv_mul_sub hn hb hb_per hb_div h₀ hu
  exact ⟨fun ε x => ε⁻¹ * (u ε x - u₀ x), fun ε x => ε⁻¹ • (∇ (u ε) x - Du₀ x), h1, h2⟩

/-- **The lower bound of `prop:macroscopic-rate`** (graph node `prop:macroscopic-rate#lower-bound`,
statement l.4914–4919, proof l.4928–4942, and with it the lower bound of the statement node
`prop:macroscopic-rate`): for a selected limit `u₀` with `Gu₀ ≠ 0` in `H⁻¹` (some `H¹` test has
`⟨Gu₀, φ⟩ ≠ 0`, the negation of the premise of `#exact-case`) and a family `u` of
normalized solutions:
* `‖Gu₀‖_{H⁻¹} ≠ 0`, and `‖b‖_{L^∞} ≠ 0`, i.e. `b ≢ 0` (l.4929–4930: `b ≡ 0` would give
  `u₀ = 1` and `Gu₀ = G1 = 0`), with `‖b‖_{L^∞} < ∞`;
* for every `ε > 0`, `ε ‖Gu_ε‖_{H⁻¹} = ‖b·∇(u_ε − u₀)‖_{H⁻¹} ≤ ‖b‖_{L^∞} ‖u_ε − u₀‖_{L²}`
  (l.4935–4940, by `eq:stationary-u` and `b·∇u₀ = 0`);
* there is `ε₁ > 0` such that for `0 < ε ≤ ε₁`, `‖Gu_ε‖_{H⁻¹} ≥ ½ ‖Gu₀‖_{H⁻¹}` (l.4931–4934)
  and `‖u_ε − u₀‖_{L²} ≥ (‖Gu₀‖_{H⁻¹} / (2‖b‖_{L^∞})) ε` (l.4914–4918, l.4942).
The division is in `ℝ≥0∞` and `‖b‖_{L^∞} ≠ 0`, so no junk value enters. Route (the source's):
`Gu_ε → Gu₀` in `H⁻¹` from `IsSelectedLimit.tendsto_h1Norm_sub` and
`hMinusOneNorm_weakDiffusion_le` (`C_G`), with `weakDiffusion_sub_left` and
`hMinusOneNorm_add_le`; `weakTransport_eq_mul_weakDiffusion` (`eq:stationary-u`),
`IsFirstIntegral.weakTransport_left_eq_zero` and `hMinusOneNorm_weakTransport_le`
(`eq:rate-operator-bounds`); for `b ≢ 0` (the source's argument, l.4929–4930, with the graph's
reading of its implicit step): if `‖b‖_{L^∞} = 0`, then `b ≡ 0` (it is continuous and periodic), so
`c = 0` and `κ_b = 0`, the criterion `IsSelectedLimit.ae_eq_one_iff` gives `u₀ = 1`,
`IsPeriodicH1With.grad_ae_eq_of_ae_eq` gives `∇u₀ = 0`, and `Gu₀ = G1 = 0`. -/
theorem IsSelectedLimit.exists_mul_le_torusL2Norm_sub (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (h₀ : IsSelectedLimit b u₀ Du₀)
    (hG : ¬ ∀ φ Dφ, IsPeriodicH1With φ Dφ → weakDiffusion b u₀ Du₀ φ Dφ = 0)
    {u : ℝ → Vec n → ℝ} (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    hMinusOneNorm (weakDiffusion b u₀ Du₀) ≠ 0 ∧
    (eLpNorm b ⊤ torusVolume ≠ 0 ∧ eLpNorm b ⊤ torusVolume ≠ ⊤) ∧
    (∀ ε, 0 < ε →
      ENNReal.ofReal ε * hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) =
          hMinusOneNorm (weakTransport b (fun x => u ε x - u₀ x)) ∧
        hMinusOneNorm (weakTransport b (fun x => u ε x - u₀ x)) ≤
          eLpNorm b ⊤ torusVolume * torusL2Norm (fun x => u ε x - u₀ x)) ∧
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ →
      hMinusOneNorm (weakDiffusion b u₀ Du₀) ≤
          2 * hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) ∧
        hMinusOneNorm (weakDiffusion b u₀ Du₀) / (2 * eLpNorm b ⊤ torusVolume) *
            ENNReal.ofReal ε ≤ torusL2Norm (fun x => u ε x - u₀ x) := by
  have hc : MemLp (acceleration b) ⊤ torusVolume := memLp_top_acceleration_of_isPeriodic hb hb_per
  have hbtop : MemLp b ⊤ torusVolume := hb_per.memLp_top hb.continuous
  have hu₀H : IsPeriodicH1With u₀ Du₀ := h₀.1.1
  have huH : ∀ ε, 0 < ε → IsPeriodicH1With (u ε) (∇ (u ε)) := fun ε hε =>
    IsCorrectedStationaryDensity.isPeriodicH1With (hu ε hε)
  -- `‖Gu₀‖_{H⁻¹} ≠ 0`: a nonzero pairing with an `H¹` test
  have hN₀ : hMinusOneNorm (weakDiffusion b u₀ Du₀) ≠ 0 := by
    intro h0
    refine hG fun φ Dφ hφ => ?_
    have h := abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le
      (fun c φ Dφ => weakDiffusion_const_mul b u₀ Du₀ c φ Dφ) le_rfl
      (by rw [h0, ENNReal.ofReal_zero]) hφ
    rw [zero_mul] at h
    exact abs_nonpos_iff.1 h
  have hN₀top : hMinusOneNorm (weakDiffusion b u₀ Du₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hc.eLpNorm_ne_top⟩) (h1Norm_ne_top hu₀H.2.2.1 hu₀H.2.2.2.1))
      (hMinusOneNorm_weakDiffusion_le hb hb_per hu₀H)
  -- `b ≢ 0` (l.4929–4930): `b ≡ 0` gives `c = κ_b = 0`, `u₀ = 1` by the criterion, `∇u₀ = 0`
  -- and `Gu₀ = G1 = 0`
  have hBtop : eLpNorm b ⊤ torusVolume ≠ ⊤ := hbtop.eLpNorm_ne_top
  have hB0 : eLpNorm b ⊤ torusVolume ≠ 0 := by
    intro h0
    have hae : ∀ᵐ x ∂torusVolume, b x = 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 h0
    have hae' : b =ᵐ[volume] fun _ => 0 :=
      ae_of_ae_torusVolume (P := fun x => b x = 0) (fun z x => by rw [hb_per z x]) hae
    have hb0 : b = fun _ => 0 := (Continuous.ae_eq_iff_eq volume hb.continuous
      continuous_const).1 hae'
    have hc0 : ∀ x, acceleration b x = 0 := fun x => by
      show fderiv ℝ b x (b x) = 0
      rw [congrFun hb0 x, map_zero]
    have hκ0 : ∀ x, divergence (acceleration b) x = 0 := fun x => by
      have e : acceleration b = fun _ => 0 := funext hc0
      rw [e]
      show ∑ i, fderiv ℝ (fun _ : Vec n => (0 : Vec n)) x (EuclideanSpace.single i 1) i = 0
      simp
    have h1 : u₀ =ᵐ[volume] fun _ => 1 :=
      (IsSelectedLimit.ae_eq_one_iff hb hb_per h₀).2.2.2.2 fun φ Dφ _ => by
        simp only [hκ0, mul_zero, integral_zero]
    have hD : Du₀ =ᵐ[volume] fun _ => 0 :=
      IsPeriodicH1With.grad_ae_eq_of_ae_eq hu₀H (isPeriodicH1With_fun_const 1)
        (ae_restrict_of_ae h1)
    refine hG fun φ Dφ _ => ?_
    show -∫ x, ⟪Du₀ x + u₀ x • acceleration b x, Dφ x⟫ ∂torusVolume = 0
    rw [neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hD] with x hx
    rw [hx, hc0 x, smul_zero, add_zero, inner_zero_left]
    rfl
  -- `ε Gu_ε = b·∇ₓ(u_ε − u₀)` against every `H¹` test (`eq:stationary-u` and `b·∇ₓu₀ = 0`)
  have hident : ∀ ε, 0 < ε → ∀ φ Dφ, IsPeriodicH1With φ Dφ →
      weakTransport b (fun x => u ε x - u₀ x) φ Dφ =
        ε * weakDiffusion b (u ε) (∇ (u ε)) φ Dφ := by
    intro ε hε φ Dφ hφ
    rw [weakTransport_sub_left hbtop (huH ε hε).2.2.1 hu₀H.2.2.1 φ hφ.2.2.2.1,
      weakTransport_eq_mul_weakDiffusion hb hb_per hb_div (hu ε hε) hφ,
      IsFirstIntegral.weakTransport_left_eq_zero hb hb_per hb_div h₀.1 hφ, sub_zero]
  have hC : ∀ ε, 0 < ε →
      ENNReal.ofReal ε * hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) =
          hMinusOneNorm (weakTransport b (fun x => u ε x - u₀ x)) ∧
        hMinusOneNorm (weakTransport b (fun x => u ε x - u₀ x)) ≤
          eLpNorm b ⊤ torusVolume * torusL2Norm (fun x => u ε x - u₀ x) := by
    intro ε hε
    refine ⟨?_, hMinusOneNorm_weakTransport_le hb hb_per ((huH ε hε).2.2.1.sub hu₀H.2.2.1)⟩
    rw [hMinusOneNorm_congr (hident ε hε), hMinusOneNorm_const_mul, Real.enorm_eq_ofReal hε.le]
  -- `Gu_ε → Gu₀` in `H⁻¹` (l.4931–4934)
  have hH1 := (IsSelectedLimit.tendsto_h1Norm_sub hn hb hb_per hb_div h₀ hu).2.2.2.2.2
  set K := 1 + eLpNorm (acceleration b) ⊤ torusVolume with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hc.eLpNorm_ne_top⟩
  have hup := ENNReal.Tendsto.const_mul hH1 (Or.inr hKtop)
  rw [mul_zero] at hup
  have hhalf : 0 < hMinusOneNorm (weakDiffusion b u₀ Du₀) / 2 :=
    ENNReal.half_pos hN₀
  have hev : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧
      K * h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) <
        hMinusOneNorm (weakDiffusion b u₀ Du₀) / 2 :=
    (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi (0 : ℝ)) => hε).and
      (hup.eventually_lt_const hhalf)
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨hN₀, ⟨hB0, hBtop⟩, hC, ε₁, hε₁, fun ε hε hεle => ?_⟩
  obtain ⟨hε', hsmall⟩ := hsub ⟨hε, hεle⟩
  -- `‖Gu₀‖ ≤ ‖G(u₀ − u_ε)‖ + ‖Gu_ε‖ ≤ ‖Gu₀‖/2 + ‖Gu_ε‖`
  have hsplit : hMinusOneNorm (weakDiffusion b u₀ Du₀) ≤
      hMinusOneNorm (weakDiffusion b (fun x => u₀ x - u ε x) (fun x => Du₀ x - ∇ (u ε) x)) +
        hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) := by
    have e : hMinusOneNorm (weakDiffusion b u₀ Du₀) = hMinusOneNorm (fun φ Dφ =>
        weakDiffusion b (fun x => u₀ x - u ε x) (fun x => Du₀ x - ∇ (u ε) x) φ Dφ +
          weakDiffusion b (u ε) (∇ (u ε)) φ Dφ) := by
      refine hMinusOneNorm_congr fun φ Dφ hφ => ?_
      rw [weakDiffusion_sub_left hc hu₀H.2.2.1 hu₀H.2.2.2.1 (huH ε hε).2.2.1
        (huH ε hε).2.2.2.1 φ hφ.2.2.2.1, sub_add_cancel]
    rw [e]
    exact hMinusOneNorm_add_le _ _
  have hdiff : hMinusOneNorm
      (weakDiffusion b (fun x => u₀ x - u ε x) (fun x => Du₀ x - ∇ (u ε) x)) ≤
        hMinusOneNorm (weakDiffusion b u₀ Du₀) / 2 := by
    refine ((hMinusOneNorm_weakDiffusion_le hb hb_per (hu₀H.sub (huH ε hε))).trans ?_).trans
      hsmall.le
    rw [h1Norm_sub_comm]
  have hle2 : hMinusOneNorm (weakDiffusion b u₀ Du₀) ≤
      2 * hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) := by
    have h : hMinusOneNorm (weakDiffusion b u₀ Du₀) ≤
        hMinusOneNorm (weakDiffusion b u₀ Du₀) / 2 +
          hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) :=
      hsplit.trans (add_le_add hdiff le_rfl)
    have h' : hMinusOneNorm (weakDiffusion b u₀ Du₀) / 2 ≤
        hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) := by
      rw [← ENNReal.sub_half hN₀top]
      exact tsub_le_iff_left.2 h
    rw [ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at h'
    rw [mul_comm]
    exact h'
  -- combining the two inequalities (l.4942)
  have h2B0 : 2 * eLpNorm b ⊤ torusVolume ≠ 0 := mul_ne_zero two_ne_zero hB0
  have h2Btop : 2 * eLpNorm b ⊤ torusVolume ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hBtop
  refine ⟨hle2, ?_⟩
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.div_le_iff h2B0 h2Btop]
  calc hMinusOneNorm (weakDiffusion b u₀ Du₀) * ENNReal.ofReal ε
      ≤ 2 * hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε))) * ENNReal.ofReal ε := by gcongr
    _ = 2 * (ENNReal.ofReal ε * hMinusOneNorm (weakDiffusion b (u ε) (∇ (u ε)))) := by ring
    _ = 2 * hMinusOneNorm (weakTransport b (fun x => u ε x - u₀ x)) := by
      rw [(hC ε hε).1]
    _ ≤ 2 * (eLpNorm b ⊤ torusVolume * torusL2Norm (fun x => u ε x - u₀ x)) := by
      gcongr
      exact (hC ε hε).2
    _ = torusL2Norm (fun x => u ε x - u₀ x) * (2 * eLpNorm b ⊤ torusVolume) := by ring

end StationaryKFP
