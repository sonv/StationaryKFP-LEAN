/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Lattice
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1ProductRule
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Calculus.Coordinates
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The shared `H¹` and first-integral API

Infrastructure, no graph node of its own (source `main-ndim-projection.tex` at commit `1f1676f`).
Small public facts that several modules use, among them those of `lem:limit-uniqueness` and of the
proof of Theorem 1.3:
* `HasWeakGradient.ae_eq` and `IsPeriodicH1With.grad_ae_eq_of_ae_eq`: weak gradients are unique
  almost everywhere on `ℝⁿ`, which the source uses without comment (l.4039–4040, l.4083–4087,
  l.4098 and the gradient conjunct of `lem:limit-uniqueness`);
* `isPeriodicH1With_fun_const` and `isFirstIntegral_fun_const`: constants are `H¹` pairs and first
  integrals (l.4091);
* `IsFirstIntegral.congr_ae` and `IsFirstIntegral.const_mul`: `𝓘_b` consists of almost
  everywhere classes and is closed under constant multiples (l.3890–3891);
* `IsPeriodicH1With.isFirstIntegral_iff`: `b·∇ₓw = 0` in `H⁻¹` if and only if almost everywhere,
  the change of carrier "in `H⁻¹`, and therefore in `L²`" of l.3990;
* `memLp_top_acceleration_of_isPeriodic`, `integrable_inner_of_memLp_two` and
  `IsCorrectedStationaryDensity.isPeriodicH1With`: public forms, under new names, of private
  helpers of other modules (`asm:standing-b`, Hölder, smooth solutions as `H¹` pairs), and
  `memLp_top_divergence_acceleration_of_isPeriodic`: `κ_b = ∇·c` is bounded (l.4075–4076);
* `tendsto_nhdsGT_zero_of_subseq_tendsto`: the subsequence principle along `ε → 0⁺`
  (l.4033–4040), Mathlib's `Filter.tendsto_of_subseq_tendsto`.

The route is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality
argument, the Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route
(Kato's inequality, a nodal lemma and the Hopf lemma), elliptic regularity, a mollifier library or
outside code. The solution `u_ε` enters only through `IsCorrectedStationaryDensity b ε u`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Weak gradients are unique** (infrastructure, no graph node): two locally
integrable weak gradients of the same function agree almost everywhere on `ℝⁿ`. The source uses
this without comment wherever it identifies `∇u` of an `H¹` function: at l.4039–4040 and
l.4083–4087 (the gradient of a subsequential limit is `∇u₀`), at l.4098 (`u₀ = 1` gives
`∇u₀ = 0`) and in the gradient conjunct of `lem:limit-uniqueness`. Route: Mathlib's
`ae_eq_of_integral_contDiff_smul_eq`, the two weak-gradient identities subtracted. -/
theorem HasWeakGradient.ae_eq {w : Vec n → ℝ} {D₁ D₂ : Vec n → Vec n}
    (h₁ : HasWeakGradient w D₁) (h₂ : HasWeakGradient w D₂) (hl₁ : LocallyIntegrable D₁)
    (hl₂ : LocallyIntegrable D₂) : D₁ =ᵐ[volume] D₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq hl₁ hl₂ fun g hg hgc => ?_
  have e₁ := h₁ g hg hgc
  have e₂ := h₂ g hg hgc
  rw [e₁] at e₂
  exact neg_injective e₂

/-- **`H¹` pairs that agree as functions agree as gradients** (infrastructure, no graph node): if
`(w, Dw)` and `(w', Dw')` are in `H¹(𝕋ⁿ)` and `w = w'` almost everywhere on the cell, then
`Dw = Dw'` almost everywhere on `ℝⁿ`. Route: periodicity carries `w = w'` to `ℝⁿ`
(`ae_of_ae_torusVolume`), `HasWeakGradient.congr_ae`, and the previous target. -/
theorem IsPeriodicH1With.grad_ae_eq_of_ae_eq {w w' : Vec n → ℝ} {Dw Dw' : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (hw' : IsPeriodicH1With w' Dw') (h : w =ᵐ[torusVolume] w') :
    Dw =ᵐ[volume] Dw' := by
  have h' : w =ᵐ[volume] w' := ae_of_ae_torusVolume (P := fun x => w x = w' x)
    (fun z x => by simp only [hw.1 z x, hw'.1 z x]) h
  have hD : HasWeakGradient w' Dw := hw.2.2.2.2.congr_ae h' (EventuallyEq.refl _ _)
  exact HasWeakGradient.ae_eq hD hw'.2.2.2.2 hw.locallyIntegrable_grad
    hw'.locallyIntegrable_grad

/-- **A constant is an `H¹` pair with gradient `0`** (infrastructure, no graph node; a public
copy, under a new name, of the private helper of `Macroscopic/LimitCorrectorRate`, which
`Examples/ShearFlow` also proves as `isPeriodicH1With_const`; the library may not import
Examples). Route: `isPeriodicH1With_gradient` and `gradient_fun_const`. -/
theorem isPeriodicH1With_fun_const (c : ℝ) :
    IsPeriodicH1With (fun _ : Vec n => c) (fun _ => 0) := by
  have h := isPeriodicH1With_gradient (w := fun _ : Vec n => c) contDiff_const (fun _ _ => rfl)
  rwa [show (∇ fun _ : Vec n => c) = fun _ => 0 from funext fun x => gradient_fun_const x c] at h

/-- **A constant is a first integral** (infrastructure, no graph node; l.4091: "the constant
function `1` belongs to `𝓘_b`"): `(c, 0) ∈ 𝓘_b` for every field `b`, since `b·0 = 0`. Route: the
previous target and `inner_zero_right`. -/
theorem isFirstIntegral_fun_const (b : Vec n → Vec n) (c : ℝ) :
    IsFirstIntegral b (fun _ => c) (fun _ => 0) := by
  exact ⟨isPeriodicH1With_fun_const c, ae_of_all _ fun x => inner_zero_right _⟩

/-- **`𝓘_b` consists of almost-everywhere classes** (infrastructure, no graph node): a periodic
`w'` and a periodic `Dw'` that agree almost everywhere on the cell with a first integral `w` and
its weak gradient form again a first integral. Route: `IsPeriodicH1With.congr_ae` (`Torus/H1`) and,
for `b·Dw' = 0` almost everywhere on `ℝⁿ`, periodicity (`ae_of_ae_torusVolume`). -/
theorem IsFirstIntegral.congr_ae {b : Vec n → Vec n} {w w' : Vec n → ℝ}
    {Dw Dw' : Vec n → Vec n} (h : IsFirstIntegral b w Dw) (hw' : IsPeriodic w')
    (hDw' : IsPeriodic Dw') (e : w' =ᵐ[torusVolume] w) (eD : Dw' =ᵐ[torusVolume] Dw) :
    IsFirstIntegral b w' Dw' := by
  refine ⟨h.1.congr_ae hw' hDw' e eD, ?_⟩
  have hD : Dw' =ᵐ[volume] Dw := ae_of_ae_torusVolume (P := fun x => Dw' x = Dw x)
    (fun z x => by simp only [hDw' z x, h.1.2.1 z x]) eD
  filter_upwards [h.2, hD] with x hx hDx
  rw [hDx]
  exact hx

/-- **`𝓘_b` is closed under constant multiples** (infrastructure, no graph node; used for
`T_k(θ)²/2`, l.3890–3891). Route: `IsPeriodicH1With.const_mul` and `inner_smul_right`. -/
theorem IsFirstIntegral.const_mul {b : Vec n → Vec n} {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (c : ℝ) (h : IsFirstIntegral b w Dw) :
    IsFirstIntegral b (fun x => c * w x) (fun x => c • Dw x) := by
  refine ⟨h.1.const_mul c, ?_⟩
  filter_upwards [h.2] with x hx
  rw [inner_smul_right, hx, mul_zero]

/-- **`b·∇ₓw = 0` in `H⁻¹` if and only if almost everywhere** (infrastructure, no graph node; the
change of carrier "in `H⁻¹`, and therefore in `L²`" of l.3990, which the step
`thm:selected-stationary-limit#limit-first-integral` leaves implicit as routine): for a smooth,
periodic, divergence-free `b` and `(w, Dw) ∈ H¹`, `w ∈ 𝓘_b` exactly when the transport pairing
`⟨b·∇ₓw, φ⟩ = −∫ w b·∇ₓφ` vanishes for every `H¹` test. Route: `→` is
`IsFirstIntegral.weakTransport_left_eq_zero` (`Torus/H1ProductRule`); `←` writes the pairing as
`∫ φ ⟪b, Dw⟫` (`weakTransport_eq_integral_mul_inner`, same module), tests with smooth periodic
approximants of `g = ⟪b, Dw⟫ ∈ L²` (`exists_tendsto_torusL2Norm_sub_of_memLp`, `Torus/H1Density`) to
get `∫ g² = 0`, and carries `g = 0` from the cell to `ℝⁿ` by periodicity. -/
theorem IsPeriodicH1With.isFirstIntegral_iff {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {w : Vec n → ℝ}
    {Dw : Vec n → Vec n} (hw : IsPeriodicH1With w Dw) :
    IsFirstIntegral b w Dw ↔ ∀ φ Dφ, IsPeriodicH1With φ Dφ → weakTransport b w φ Dφ = 0 := by
  constructor
  · intro h φ Dφ hφ
    exact IsFirstIntegral.weakTransport_left_eq_zero hb hb_per hb_div h hφ
  · intro h
    set g : Vec n → ℝ := fun x => ⟪b x, Dw x⟫ with hg_def
    obtain ⟨Cb, hCb⟩ := hb_per.exists_norm_le hb.continuous
    have hC0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
    have hg2 : MemLp g 2 torusVolume := by
      refine (hw.2.2.2.1.norm.const_mul Cb).of_le
        (hb.continuous.aestronglyMeasurable.inner hw.2.2.2.1.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0, abs_norm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hCb x) (norm_nonneg _))
    obtain ⟨v, hv, hv_per, -, hvlim⟩ := exists_tendsto_torusL2Norm_sub_of_memLp hg2
    have h0 : ∀ N, ∫ x, g x * v N x ∂torusVolume = 0 := by
      intro N
      have hvN := isPeriodicH1With_gradient ((hv N).of_le (by simp)) (hv_per N)
      have e := h (v N) (∇ (v N)) hvN
      rw [weakTransport_eq_integral_mul_inner hb hb_per hb_div hw hvN] at e
      rw [← e]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have hlim := tendsto_integral_mul_of_tendsto_torusL2Norm hg2 hvlim
    have hgg : ∫ x, g x * g x ∂torusVolume = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => (h0 N).symm)
    have hg0 : ∀ᵐ x ∂torusVolume, g x = 0 := by
      have hint : Integrable (fun x => g x * g x) torusVolume := hg2.integrable_mul hg2
      have := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (g x)) hint).1 hgg
      filter_upwards [this] with x hx
      exact mul_self_eq_zero.1 hx
    refine ⟨hw, ae_of_ae_torusVolume (P := fun x => ⟪b x, Dw x⟫ = 0)
      (fun z x => by simp only [hb_per z x, hw.2.1 z x]) hg0⟩

/-- **The acceleration of a smooth periodic flow is essentially bounded** (infrastructure, no
graph node; `asm:standing-b`: `c = (D_x b) b` is bounded on the torus, which the source uses
without comment at l.3900–3901 and l.4011–4014; a public copy, under a new name, of the private
`memLp_top_acceleration` of several modules). Route: `IsPeriodic.isPeriodic_acceleration`,
`continuous_acceleration`, `IsPeriodic.memLp_top`. -/
theorem memLp_top_acceleration_of_isPeriodic {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : MemLp (acceleration b) ⊤ torusVolume := by
  exact hb_per.isPeriodic_acceleration.memLp_top (continuous_acceleration (hb.of_le (by simp)))

/-- **`κ_b = ∇·c` is essentially bounded** (infrastructure, no graph node; `asm:standing-b`:
`κ_b` is continuous and periodic, so the norm `‖κ_b‖_{L^∞}` that the source uses at l.4075–4076
is finite). Route: `contDiff_acceleration`, `continuous_divergence`, `isPeriodic_divergence`,
`IsPeriodic.memLp_top`. -/
theorem memLp_top_divergence_acceleration_of_isPeriodic {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    MemLp (divergence (acceleration b)) ⊤ torusVolume := by
  exact (isPeriodic_divergence hb_per.isPeriodic_acceleration).memLp_top
    (continuous_divergence ((contDiff_acceleration hb).of_le (by simp)))

/-- **The inner product of two `L²` fields is integrable on the cell** (infrastructure, no graph
node; a public copy, under a new name, of the private `integrable_inner_of_memLp` of
`Torus/H1ProductRule` and `Macroscopic/WeightedDirichletH1`). Route: Hölder,
`|⟪F, G⟫| ≤ ‖F‖ ‖G‖`. -/
theorem integrable_inner_of_memLp_two {F G : Vec n → Vec n} (hF : MemLp F 2 torusVolume)
    (hG : MemLp G 2 torusVolume) : Integrable (fun x => ⟪F x, G x⟫) torusVolume := by
  have h : Integrable (fun x => ‖F x‖ * ‖G x‖) torusVolume := hF.norm.integrable_mul hG.norm
  refine h.mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- **A normalized smooth solution is an `H¹` pair with its classical gradient** (infrastructure,
no graph node; a public form of the private `isPeriodicH1With_of_contDiff` of several modules).
Route: `isPeriodicH1With_gradient` with `hu.1` and `hu.2.1`. -/
theorem IsCorrectedStationaryDensity.isPeriodicH1With {b : Vec n → Vec n} {ε : ℝ}
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) : IsPeriodicH1With u (∇ u) := by
  exact isPeriodicH1With_gradient (hu.1.of_le (by simp)) hu.2.1

/-- **The subsequence principle along `ε → 0⁺`** (infrastructure, no graph node; the argument by
contradiction of l.4033–4038, "applied to continuous linear functionals on `H¹`" at
l.4039–4040): if along every sequence `ε_j > 0` with `ε_j → 0` some reindexing `ε_{φ(j)}` (a
subsequence, for instance) makes `f(ε_{φ(j)})` tend to `l`, then `f` tends to `l` along `𝓝[>] 0`.
Route: Mathlib's `Filter.tendsto_of_subseq_tendsto` (`𝓝[>] 0` is countably generated); a sequence
tending to `𝓝[>] 0` is eventually positive, so shift it before applying the hypothesis. -/
theorem tendsto_nhdsGT_zero_of_subseq_tendsto {β : Type*} {f : ℝ → β} {l : Filter β}
    (h : ∀ εs : ℕ → ℝ, (∀ j, 0 < εs j) → Tendsto εs atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, Tendsto (fun j => f (εs (φ j))) atTop l) :
    Tendsto f (𝓝[>] 0) l := by
  refine Filter.tendsto_of_subseq_tendsto fun x hx => ?_
  obtain ⟨hx0, hxpos⟩ := tendsto_nhdsWithin_iff.1 hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxpos
  obtain ⟨φ, hφ⟩ := h (fun j => x (j + N)) (fun j => hN _ (Nat.le_add_left _ _))
    ((tendsto_add_atTop_iff_nat N).2 hx0)
  exact ⟨fun j => φ j + N, hφ⟩

end StationaryKFP
