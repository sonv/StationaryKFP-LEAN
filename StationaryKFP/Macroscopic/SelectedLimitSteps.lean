/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Torus.Rellich
import StationaryKFP.Torus.H1ChainRule
import StationaryKFP.Torus.H1Basics
import StationaryKFP.Macroscopic.StationaryBounds
import StationaryKFP.Macroscopic.WeakEquation
import StationaryKFP.Macroscopic.FirstIntegralTest
import StationaryKFP.Torus.AESubsequence
import StationaryKFP.Torus.OperatorBounds
import StationaryKFP.Torus.H1Operators
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.WeakIntegrationByParts
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.Basic
import StationaryKFP.Calculus.Coordinates
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Steps 1–2 of Theorem 1.3 and the limit energy identity

Graph nodes `thm:selected-stationary-limit#compactness`,
`#limit-bounds`, `#limit-first-integral` and `#variational-limit` (Steps 1–2 of the proof of
Theorem 1.3, `main-ndim-projection.tex` at commit `1f1676f`, l.3951–4018) and
`#energy-identity-limit` (Step 5, l.4063–4072). Along every sequence `ε_j > 0` the normalized
solutions are bounded above and away from zero and bounded in `H¹(𝕋ⁿ)`, a subsequence converges
weakly in `H¹` and strongly in `L²` (Rellich, `Torus/Rellich`), and the limit keeps the bounds
and the mass; if `ε_j → 0`, the limit is a first integral and solves
`eq:selected-limit-variational`. A bounded solution satisfies the limit energy identity, by the
bounded product rule (`Torus/H1ChainRule`).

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

/-- `‖(w, Dw)‖_{H¹} ≤ 2C` when both components have `L²` norm at most `C ≥ 0`, by
`(a² + b²)^{1/2} ≤ a + b` in `ℝ≥0∞`. -/
private theorem h1Norm_le_ofReal_two_mul {w : Vec n → ℝ} {Dw : Vec n → Vec n} {C : ℝ}
    (hC : 0 ≤ C) (hw : torusL2Norm w ≤ ENNReal.ofReal C)
    (hDw : torusL2Norm Dw ≤ ENNReal.ofReal C) : h1Norm w Dw ≤ ENNReal.ofReal (2 * C) := by
  have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  show (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * C)
  calc (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)
      ≤ (torusL2Norm w ^ 2) ^ (1 / 2 : ℝ) + (torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    _ = torusL2Norm w + torusL2Norm Dw := by rw [hsq, hsq]
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C := add_le_add hw hDw
    _ = ENNReal.ofReal (2 * C) := by rw [two_mul, ENNReal.ofReal_add hC hC]

/-- **Step 1 of Theorem 1.3, compactness** (graph node `thm:selected-stationary-limit#compactness`,
l.3951–3966): there are constants `0 < c < C`, depending only on `n` and `b`, such that every
normalized solution `u` of `eq:stationary-approx` at every `ε > 0` (the source: `0 < ε ≤ 1`)
satisfies `c ≤ u ≤ C` and `‖u‖_{H¹} ≤ C` (l.3952–3957); and for every sequence `ε_j > 0` (the
source: `ε_j ∈ (0, 1]`, `ε_j → 0`, which this step does not use) and solutions `v_j` at `ε_j`
there are a subsequence and `u₀ ∈ H¹(𝕋ⁿ)` with `v_j ⇀ u₀` weakly in `H¹` (both components weakly
in `L²`) and `v_j → u₀` strongly in `L²` (l.3958–3966). Route:
`exists_stationary_bounds` (its constant enlarged so that it also bounds the `H¹` norm, by
`|𝕋ⁿ| = 1`), `IsCorrectedStationaryDensity.isPeriodicH1With`, and
`exists_strictMono_isPeriodicH1With_strongLimit` (`Torus/Rellich`). -/
theorem exists_uniform_bounds_and_strongLimit (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      (∀ ε, 0 < ε → ∀ u, IsCorrectedStationaryDensity b ε u →
        (∀ x, c ≤ u x ∧ u x ≤ C) ∧ h1Norm u (∇ u) ≤ ENNReal.ofReal C) ∧
      ∀ εs : ℕ → ℝ, (∀ j, 0 < εs j) → ∀ v : ℕ → Vec n → ℝ,
        (∀ j, IsCorrectedStationaryDensity b (εs j) (v j)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ : Vec n → ℝ, ∃ Du₀ : Vec n → Vec n,
          IsPeriodicH1With u₀ Du₀ ∧
          Tendsto (fun j => torusL2Norm (fun x => v (φ j) x - u₀ x)) atTop (𝓝 0) ∧
          (∀ g, MemLp g 2 torusVolume → Tendsto (fun j => ∫ x, v (φ j) x * g x ∂torusVolume)
            atTop (𝓝 (∫ x, u₀ x * g x ∂torusVolume))) ∧
          (∀ G, MemLp G 2 torusVolume →
            Tendsto (fun j => ∫ x, ⟪∇ (v (φ j)) x, G x⟫ ∂torusVolume) atTop
              (𝓝 (∫ x, ⟪Du₀ x, G x⟫ ∂torusVolume))) := by
  obtain ⟨c, C, hc, hcC, hbd⟩ := exists_stationary_bounds hn hb hb_per hb_div
  have hC0 : 0 < C := hc.trans hcC
  have hH1 : ∀ ε, 0 < ε → ∀ u, IsCorrectedStationaryDensity b ε u →
      (∀ x, c ≤ u x ∧ u x ≤ 2 * C) ∧ h1Norm u (∇ u) ≤ ENNReal.ofReal (2 * C) := by
    intro ε hε u hu
    obtain ⟨hb1, -, hb3⟩ := hbd ε hε u hu
    refine ⟨fun x => ⟨(hb1 x).1, by linarith [(hb1 x).2]⟩, ?_⟩
    have hL2 : torusL2Norm u ≤ ENNReal.ofReal C := by
      have h := eLpNorm_le_of_ae_bound (p := 2) (μ := torusVolume) (f := u) (C := C)
        hu.1.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (hc.trans_le (hb1 x).1)]
          exact (hb1 x).2)
      rw [Measure.restrict_apply_univ, volume_unitCube, ENNReal.one_rpow, one_mul] at h
      exact h
    exact h1Norm_le_ofReal_two_mul hC0.le hL2 hb3
  refine ⟨c, 2 * C, hc, by linarith, hH1, fun εs hε v hv => ?_⟩
  exact exists_strictMono_isPeriodicH1With_strongLimit (w := v) (Dw := fun j => ∇ (v j))
    (fun j => IsCorrectedStationaryDensity.isPeriodicH1With (hv j)) ENNReal.ofReal_ne_top
    (fun j => (hH1 (εs j) (hε j) (v j) (hv j)).2)

/-- **Step 1 of Theorem 1.3, the bounds and the mass pass to the limit** (graph node
`thm:selected-stationary-limit#limit-bounds`, l.3967–3974): if solutions `v_j` at `ε_j` satisfy
`c ≤ v_j ≤ C` and converge in `L²(𝕋ⁿ)` to a periodic `u₀`, then `c ≤ u₀ ≤ C` almost everywhere
on `ℝⁿ` (through an almost everywhere convergent subsequence, l.3967–3968),
`|∫ u₀ − 1| ≤ ‖u₀ − v_j‖_{L²}` for every `j` (l.3969–3973), and `∫ u₀ = 1` (l.3974). Route:
`ae_bounds_of_tendsto_torusL2Norm` (the use-site form of `ext:ae-subsequence`), the masses
`∫ v_j = 1`, and `tendsto_integral_mul_of_tendsto_torusL2Norm` with `a = 1`. -/
theorem ae_bounds_and_integral_eq_one_of_tendsto {b : Vec n → Vec n} {εs : ℕ → ℝ}
    {v : ℕ → Vec n → ℝ} (hv : ∀ j, IsCorrectedStationaryDensity b (εs j) (v j)) {c C : ℝ}
    (hbd : ∀ j x, c ≤ v j x ∧ v j x ≤ C) {u₀ : Vec n → ℝ} (hu₀ : IsPeriodic u₀)
    (hL2 : Tendsto (fun j => torusL2Norm (fun x => v j x - u₀ x)) atTop (𝓝 0)) :
    (∀ᵐ x, c ≤ u₀ x ∧ u₀ x ≤ C) ∧
      (∀ j, ENNReal.ofReal |∫ x, u₀ x ∂torusVolume - 1| ≤
        torusL2Norm (fun x => u₀ x - v j x)) ∧
      ∫ x, u₀ x ∂torusVolume = 1 := by
  have hmass : ∫ x, u₀ x ∂torusVolume = 1 := by
    have h := tendsto_integral_mul_of_tendsto_torusL2Norm (a := fun _ => (1 : ℝ))
      (memLp_const 1) hL2
    simp only [one_mul, (fun j => (hv j).2.2.2 : ∀ j, ∫ x, v j x ∂torusVolume = 1)] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  refine ⟨ae_bounds_of_tendsto_torusL2Norm hbd hu₀ hL2, fun j => ?_, hmass⟩
  rw [hmass, sub_self, abs_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- **Step 2 of Theorem 1.3, the limit is a first integral** (graph node
`thm:selected-stationary-limit#limit-first-integral`, l.3976–3991): there is `C_G > 0`, depending
only on `b`, such that for every sequence `ε_j > 0` with `ε_j → 0`, solutions `v_j` at `ε_j` with
`‖v_j‖_{H¹} ≤ K`, and every `u₀ ∈ H¹(𝕋ⁿ)` with `v_j → u₀` in `L²`:
`‖b·∇v_j‖_{H⁻¹} = ε_j ‖Gv_j‖_{H⁻¹} ≤ C_G K ε_j → 0` (l.3977–3982); for every `ψ ∈ H¹`,
`⟨b·∇v_j − b·∇u₀, ψ⟩ = −∫ (v_j − u₀) b·∇ψ → 0` (l.3984–3988); hence `b·∇u₀ = 0` in `H⁻¹`, and
therefore in `L²`, i.e. almost everywhere, and `u₀ ∈ 𝓘_b` (l.3990–3991). The constant
`C_b = C_G K` of the source is `C_G` times the uniform `H¹` bound. Route:
`weakTransport_eq_mul_weakDiffusion` (`eq:stationary-u`), `hMinusOneNorm_congr`,
`hMinusOneNorm_const_mul`, `hMinusOneNorm_weakDiffusion_le` (`eq:rate-operator-bounds`,
`C_G = 1 + ‖c‖_{L^∞}`), `weakTransport_sub_left`, `tendsto_weakTransport_of_tendsto_torusL2Norm`,
`abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le`, uniqueness of limits, and
`IsPeriodicH1With.isFirstIntegral_iff` for the change of carrier. -/
theorem exists_isFirstIntegral_of_tendsto_torusL2Norm {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ CG : ℝ, 0 < CG ∧ ∀ (εs : ℕ → ℝ) (v : ℕ → Vec n → ℝ) (K : ℝ) (u₀ : Vec n → ℝ)
      (Du₀ : Vec n → Vec n), (∀ j, 0 < εs j) → Tendsto εs atTop (𝓝 0) →
      (∀ j, IsCorrectedStationaryDensity b (εs j) (v j)) →
      (∀ j, h1Norm (v j) (∇ (v j)) ≤ ENNReal.ofReal K) → IsPeriodicH1With u₀ Du₀ →
      Tendsto (fun j => torusL2Norm (fun x => v j x - u₀ x)) atTop (𝓝 0) →
        (∀ j, hMinusOneNorm (weakTransport b (v j)) =
            ENNReal.ofReal (εs j) * hMinusOneNorm (weakDiffusion b (v j) (∇ (v j))) ∧
          hMinusOneNorm (weakTransport b (v j)) ≤ ENNReal.ofReal (CG * K * εs j)) ∧
        Tendsto (fun j => hMinusOneNorm (weakTransport b (v j))) atTop (𝓝 0) ∧
        (∀ ψ Dψ, IsPeriodicH1With ψ Dψ →
          (∀ j, weakTransport b (v j) ψ Dψ - weakTransport b u₀ ψ Dψ =
            -∫ x, (v j x - u₀ x) * ⟪b x, Dψ x⟫ ∂torusVolume) ∧
          Tendsto (fun j => weakTransport b (v j) ψ Dψ - weakTransport b u₀ ψ Dψ) atTop
            (𝓝 0)) ∧
        (∀ ψ Dψ, IsPeriodicH1With ψ Dψ → weakTransport b u₀ ψ Dψ = 0) ∧
        (∀ᵐ x, ⟪b x, Du₀ x⟫ = 0) ∧ IsFirstIntegral b u₀ Du₀ := by
  have hc := memLp_top_acceleration_of_isPeriodic hb hb_per
  have hbinf : MemLp b ⊤ torusVolume := hb_per.memLp_top hb.continuous
  have hCG0 : 0 < 1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal := by positivity
  refine ⟨1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal, hCG0, ?_⟩
  intro εs v K u₀ Du₀ hε hε0 hv hK hu₀ hL2
  have hCG : 1 + eLpNorm (acceleration b) ⊤ torusVolume =
      ENNReal.ofReal (1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hc.eLpNorm_ne_top]
  have hvH : ∀ j, IsPeriodicH1With (v j) (∇ (v j)) := fun j =>
    IsCorrectedStationaryDensity.isPeriodicH1With (hv j)
  have h1 : ∀ j, hMinusOneNorm (weakTransport b (v j)) =
      ENNReal.ofReal (εs j) * hMinusOneNorm (weakDiffusion b (v j) (∇ (v j))) := fun j => by
    rw [hMinusOneNorm_congr (ℓ' := fun φ Dφ => εs j * weakDiffusion b (v j) (∇ (v j)) φ Dφ)
      (fun φ Dφ hφ => weakTransport_eq_mul_weakDiffusion hb hb_per hb_div (hv j) hφ),
      hMinusOneNorm_const_mul, Real.enorm_eq_ofReal (hε j).le]
  have h2 : ∀ j, hMinusOneNorm (weakTransport b (v j)) ≤
      ENNReal.ofReal ((1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal) * K * εs j) := by
    intro j
    rw [h1 j]
    calc ENNReal.ofReal (εs j) * hMinusOneNorm (weakDiffusion b (v j) (∇ (v j)))
        ≤ ENNReal.ofReal (εs j) *
          ((1 + eLpNorm (acceleration b) ⊤ torusVolume) * h1Norm (v j) (∇ (v j))) := by
          gcongr
          exact hMinusOneNorm_weakDiffusion_le hb hb_per (hvH j)
      _ ≤ ENNReal.ofReal (εs j) *
          (ENNReal.ofReal (1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal) *
            ENNReal.ofReal K) := by
          rw [hCG]
          gcongr
          exact hK j
      _ = ENNReal.ofReal
          ((1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal) * K * εs j) := by
          rw [← ENNReal.ofReal_mul hCG0.le, ← ENNReal.ofReal_mul (hε j).le, mul_comm]
  have h3 : Tendsto (fun j => hMinusOneNorm (weakTransport b (v j))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (hε0.const_mul ((1 + (eLpNorm (acceleration b) ⊤ torusVolume).toReal) * K))
    rw [mul_zero, ENNReal.ofReal_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) h2
  have hpair : ∀ ψ Dψ, IsPeriodicH1With ψ Dψ →
      (∀ j, weakTransport b (v j) ψ Dψ - weakTransport b u₀ ψ Dψ =
        -∫ x, (v j x - u₀ x) * ⟪b x, Dψ x⟫ ∂torusVolume) ∧
      Tendsto (fun j => weakTransport b (v j) ψ Dψ - weakTransport b u₀ ψ Dψ) atTop
        (𝓝 0) := by
    intro ψ Dψ hψ
    refine ⟨fun j => ?_, ?_⟩
    · rw [← weakTransport_sub_left hbinf (hvH j).2.2.1 hu₀.2.2.1 ψ hψ.2.2.2.1]
      rfl
    · have hG : Tendsto (fun _ : ℕ => torusL2Norm (fun x => Dψ x - Dψ x)) atTop (𝓝 0) := by
        simp only [sub_self]
        exact tendsto_const_nhds.congr fun _ => eLpNorm_fun_zero.symm
      have h := (tendsto_weakTransport_of_tendsto_torusL2Norm hbinf hu₀.2.2.1 hψ.2.2.2.1 hL2
        hG (fun _ => ψ) ψ).sub_const (weakTransport b u₀ ψ Dψ)
      rwa [sub_self] at h
  have h4 : ∀ ψ Dψ, IsPeriodicH1With ψ Dψ → weakTransport b u₀ ψ Dψ = 0 := by
    intro ψ Dψ hψ
    have hne : ∀ j, hMinusOneNorm (weakTransport b (v j)) ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h2 j)
    have hbd : ∀ j, ‖weakTransport b (v j) ψ Dψ‖ ≤
        (hMinusOneNorm (weakTransport b (v j))).toReal * (h1Norm ψ Dψ).toReal := fun j => by
      rw [Real.norm_eq_abs]
      exact abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le (weakTransport_const_mul b (v j))
        ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (hne j)).ge hψ
    have hlim : Tendsto (fun j => (hMinusOneNorm (weakTransport b (v j))).toReal *
        (h1Norm ψ Dψ).toReal) atTop (𝓝 0) := by
      have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3).mul_const
        (h1Norm ψ Dψ).toReal
      rwa [ENNReal.toReal_zero, zero_mul] at h
    have hz := squeeze_zero_norm hbd hlim
    have hu := (hpair ψ Dψ hψ).2.add_const (weakTransport b u₀ ψ Dψ)
    simp only [sub_add_cancel, zero_add] at hu
    exact tendsto_nhds_unique hu hz
  have hfi := (IsPeriodicH1With.isFirstIntegral_iff hb hb_per hb_div hu₀).2 h4
  exact ⟨fun j => ⟨h1 j, h2 j⟩, h3, hpair, h4, hfi.2, hfi⟩

/-- **Step 2 of Theorem 1.3, the limit solves the variational problem** (graph node
`thm:selected-stationary-limit#variational-limit`, l.4007–4016, with l.3993–4006 and
l.4017–4018): if solutions `v_j` at `ε_j > 0` converge to `u₀` strongly in `L²` with
`∇v_j ⇀ Du₀` weakly in `L²`, and `u₀ ∈ 𝓘_b` (`#limit-first-integral`) has mass one
(`#limit-bounds`), then `∫ (∇u₀ + c u₀)·∇φ = 0` for every `φ ∈ 𝓘_b`, i.e. `u₀` solves
`eq:selected-limit-variational`. The test functions are all `H¹` first integrals, with no density
of smooth ones (l.4017–4018). Route: `integral_inner_eq_zero_of_isFirstIntegral`
(`eq:exact-first-integral-test`) at each `ε_j`; the gradient term by the weak convergence with
`G = Dφ`, the `c` term by `tendsto_integral_mul_of_tendsto_torusL2Norm` with
`a = ⟪c, Dφ⟫ ∈ L²` (`asm:standing-b`: `c` is bounded, `IsPeriodic.exists_norm_le` with
`IsPeriodic.isPeriodic_acceleration` and `continuous_acceleration`). -/
theorem isSelectedLimit_of_tendsto {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {εs : ℕ → ℝ}
    (hε : ∀ j, 0 < εs j) {v : ℕ → Vec n → ℝ}
    (hv : ∀ j, IsCorrectedStationaryDensity b (εs j) (v j)) {u₀ : Vec n → ℝ}
    {Du₀ : Vec n → Vec n} (hfi : IsFirstIntegral b u₀ Du₀)
    (hmass : ∫ x, u₀ x ∂torusVolume = 1)
    (hL2 : Tendsto (fun j => torusL2Norm (fun x => v j x - u₀ x)) atTop (𝓝 0))
    (hD : ∀ G, MemLp G 2 torusVolume → Tendsto (fun j => ∫ x, ⟪∇ (v j) x, G x⟫ ∂torusVolume)
      atTop (𝓝 (∫ x, ⟪Du₀ x, G x⟫ ∂torusVolume))) :
    IsSelectedLimit b u₀ Du₀ := by
  refine ⟨hfi, hmass, fun φ Dφ hφ => ?_⟩
  have hDφ := hφ.1.2.2.2.1
  have hcc : Continuous (acceleration b) := continuous_acceleration (hb.of_le (by simp))
  obtain ⟨Cc, hCc⟩ := hb_per.isPeriodic_acceleration.exists_norm_le hcc
  have ha : MemLp (fun x => ⟪acceleration b x, Dφ x⟫) 2 torusVolume := by
    refine MemLp.of_le (g := fun x => Cc • Dφ x) (hDφ.const_smul Cc)
      (hcc.aestronglyMeasurable.inner hDφ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    calc |⟪acceleration b x, Dφ x⟫| ≤ ‖acceleration b x‖ * ‖Dφ x‖ := abs_real_inner_le_norm _ _
      _ ≤ |Cc| * ‖Dφ x‖ := by gcongr; exact (hCc x).trans (le_abs_self Cc)
  have hsplit : ∀ (f : Vec n → ℝ) (Df : Vec n → Vec n), MemLp f 2 torusVolume →
      MemLp Df 2 torusVolume →
      ∫ x, ⟪Df x + f x • acceleration b x, Dφ x⟫ ∂torusVolume =
        (∫ x, ⟪Df x, Dφ x⟫ ∂torusVolume) +
          ∫ x, ⟪acceleration b x, Dφ x⟫ * f x ∂torusVolume := by
    intro f Df hf hDf
    have hI : Integrable (fun x => ⟪acceleration b x, Dφ x⟫ * f x) torusVolume :=
      ha.integrable_mul hf
    rw [← integral_add (integrable_inner_of_memLp_two hDf hDφ) hI]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have hlim := (hD Dφ hDφ).add (tendsto_integral_mul_of_tendsto_torusL2Norm ha hL2)
  have h0 : ∀ j, (∫ x, ⟪∇ (v j) x, Dφ x⟫ ∂torusVolume) +
      ∫ x, ⟪acceleration b x, Dφ x⟫ * v j x ∂torusVolume = 0 := fun j => by
    have hvH := IsCorrectedStationaryDensity.isPeriodicH1With (hv j)
    rw [← hsplit (v j) (∇ (v j)) hvH.2.2.1 hvH.2.2.2.1]
    exact integral_inner_eq_zero_of_isFirstIntegral hb hb_per hb_div (hε j) (hv j) hφ
  simp only [h0] at hlim
  rw [hsplit u₀ Du₀ hfi.1.2.2.1 hfi.1.2.2.2.1]
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- **Step 5 of Theorem 1.3, the energy identity at the limit** (graph node
`thm:selected-stationary-limit#energy-identity-limit`, l.4063–4072): for a solution `u₀ ∈ 𝓘_b` of
`eq:selected-limit-variational` with `u₀ ∈ L^∞` (`|u₀| ≤ M` almost everywhere on the cell),
`u₀² ∈ H¹(𝕋ⁿ)` with `∇(u₀²) = 2u₀∇u₀` (l.4065–4067), and
`‖∇u₀‖² = −∫ c u₀·∇u₀ = ½ ∫ κ_b u₀²` (l.4068–4072), in the form of
`IsCorrectedStationaryDensity.integral_norm_gradient_sq_eq`. Route: the bounded
product rule `IsPeriodicH1With.mul_of_bounded` at `f = g = u₀` (the "chain rule" of l.4065 is the
bounded product rule), the variational identity at `φ = u₀` (l.4063–4064), and
`integral_inner_mul_weakGradient` with `ψ = c` for the integration by parts. -/
theorem IsSelectedLimit.integral_norm_sq_eq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n}
    (h₀ : IsSelectedLimit b u₀ Du₀) {M : ℝ} (hM : ∀ᵐ x ∂torusVolume, |u₀ x| ≤ M) :
    IsPeriodicH1With (fun x => u₀ x ^ 2) (fun x => (2 * u₀ x) • Du₀ x) ∧
      ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume = -∫ x, u₀ x * ⟪acceleration b x, Du₀ x⟫ ∂torusVolume ∧
      -∫ x, u₀ x * ⟪acceleration b x, Du₀ x⟫ ∂torusVolume =
        (1 / 2) * ∫ x, divergence (acceleration b) x * u₀ x ^ 2 ∂torusVolume := by
  have hH := h₀.1.1
  have hsq : IsPeriodicH1With (fun x => u₀ x ^ 2) (fun x => (2 * u₀ x) • Du₀ x) := by
    convert IsPeriodicH1With.mul_of_bounded hH hH hM hM using 1
    · funext x
      ring
    · funext x
      rw [two_mul, add_smul]
  have hc := memLp_top_acceleration_of_isPeriodic hb hb_per
  refine ⟨hsq, ?_, ?_⟩
  · have hi1 : Integrable (fun x => ‖Du₀ x‖ ^ 2) torusVolume :=
      (memLp_two_iff_integrable_sq_norm hH.2.2.2.1.aestronglyMeasurable).1 hH.2.2.2.1
    have huc : MemLp (fun x => u₀ x • acceleration b x) 2 torusVolume := hH.2.2.1.smul hc
    have hi2 : Integrable (fun x => u₀ x * ⟪acceleration b x, Du₀ x⟫) torusVolume :=
      (integrable_inner_of_memLp_two huc hH.2.2.2.1).congr
        (Eventually.of_forall fun x => real_inner_smul_left _ _ _)
    rw [eq_neg_iff_add_eq_zero, ← integral_add hi1 hi2, ← h₀.2.2 u₀ Du₀ h₀.1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · have hibp := integral_inner_mul_weakGradient (contDiff_acceleration hb)
      hb_per.isPeriodic_acceleration hsq
    have e : (fun x => ⟪acceleration b x, (2 * u₀ x) • Du₀ x⟫) =
        fun x => 2 * (u₀ x * ⟪acceleration b x, Du₀ x⟫) := by
      funext x
      rw [real_inner_smul_right]
      ring
    rw [e, integral_const_mul] at hibp
    linarith

end StationaryKFP
