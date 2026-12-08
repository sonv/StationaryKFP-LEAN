/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.WeakCompactness
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.AESubsequence
import StationaryKFP.Torus.H1ProductRule
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Calculus.Composition
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Basic
import StationaryKFP.Calculus.Coordinates
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The chain rule for `C¹` outer functions, the bounded product rule and the reciprocal

The external input `ext:sobolev-chain-rule` (named at l.3855–3861 of `main-ndim-projection.tex` at
commit `1f1676f`; use sites l.3854–3891 and l.4065–4067), PARTIAL together with
`Torus/H1Truncation`:
* `hasWeakGradient_of_tendsto_torusL2Norm`: the strong closure lemma (`H¹` pairs converging in
  `L²`, both components, to a periodic square integrable pair);
* `IsPeriodicH1With.comp_contDiff` and `IsFirstIntegral.comp_contDiff`: the chain rule for
  `G ∈ C¹(ℝ)` with bounded `G'`;
* `IsPeriodicH1With.mul_of_bounded` and `IsFirstIntegral.mul_of_bounded`: the product rule on
  `H¹ ∩ L^∞` (its use sites `ũ/w`, `T_k(θ)²/2` and `u₀²`; the "chain rule" of l.4065 is this
  product rule);
* `IsPeriodicH1With.inv_of_le` and `IsFirstIntegral.inv_of_le`: the reciprocal of a function
  bounded below by `a > 0` (l.3860–3861).

Together with `Torus/H1Truncation` these are the forms of `ext:sobolev-chain-rule` that its use
sites need: the `C¹` chain rule with bounded derivative, the reciprocal, the bounded product rule,
the positive part, Stampacchia's fact and the truncations `T_k`. The clause for a general Lipschitz
`G` is not stated and not used (PARTIAL). Route: the density lemma
`IsPeriodicH1With.exists_tendsto_h1Norm_sub` (ruling R6's "smooth functions first"), an almost
everywhere convergent subsequence (`ext:ae-subsequence`, `Torus/AESubsequence`), dominated
convergence and the strong closure lemma; the reciprocal is the `C¹` chain rule at a `C¹` extension
of `t ↦ 1/t` from `[a, ∞)`; the product rule is `IsPeriodicH1With.hasWeakGradient_mul`.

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

/-! ### Private helpers -/

private theorem abs_sub_le_of_abs_deriv_le {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {L : ℝ}
    (hL : ∀ t, |deriv G t| ≤ L) (a b : ℝ) : |G a - G b| ≤ L * |a - b| := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hlip : LipschitzWith (Real.toNNReal L) G :=
    lipschitzWith_of_nnnorm_deriv_le (hG.differentiable one_ne_zero) fun t => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL0, Real.norm_eq_abs]
      exact hL t
  have h := hlip.dist_le_mul a b
  rwa [Real.coe_toNNReal _ hL0, Real.dist_eq, Real.dist_eq] at h

private theorem eLpNorm_eq_ofReal_sqrt_vec {F : Vec n → Vec n} (hF : MemLp F 2 torusVolume) :
    eLpNorm F 2 torusVolume = ENNReal.ofReal (Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂torusVolume)) := by
  rw [← eLpNorm_norm _ hF.aestronglyMeasurable]
  exact eLpNorm_two_eq_ofReal_sqrt_integral_sq hF.norm

private noncomputable def recipExt (a t : ℝ) : ℝ := a⁻¹ - ∫ s in a..t, ((max s a)⁻¹) ^ 2

private theorem continuous_recipIntegrand {a : ℝ} (ha : 0 < a) :
    Continuous fun s : ℝ => ((max s a)⁻¹) ^ 2 :=
  ((continuous_id.max continuous_const).inv₀ fun _ => (lt_max_of_lt_right ha).ne').pow 2

private theorem hasDerivAt_recipExt {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (recipExt a) (-((max t a)⁻¹) ^ 2) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := a) (b := t)
    ((continuous_recipIntegrand ha).intervalIntegrable _ _)
    ((continuous_recipIntegrand ha).stronglyMeasurableAtFilter _ _)
    (continuous_recipIntegrand ha).continuousAt
  exact h.const_sub a⁻¹

private theorem deriv_recipExt {a : ℝ} (ha : 0 < a) :
    deriv (recipExt a) = fun t => -((max t a)⁻¹) ^ 2 :=
  funext fun t => (hasDerivAt_recipExt ha t).deriv

private theorem contDiff_recipExt {a : ℝ} (ha : 0 < a) : ContDiff ℝ 1 (recipExt a) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_recipExt ha t).differentiableAt, ?_⟩
  rw [deriv_recipExt ha]
  exact (continuous_recipIntegrand ha).neg

private theorem abs_deriv_recipExt_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |deriv (recipExt a) t| ≤ (a⁻¹) ^ 2 := by
  rw [deriv_recipExt ha, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have h1 : 0 < max t a := lt_max_of_lt_right ha
  have h2 : (max t a)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (le_max_right _ _)
  exact pow_le_pow_left₀ (inv_nonneg.2 h1.le) h2 2

private theorem recipExt_eq {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : a ≤ t) : recipExt a t = t⁻¹ := by
  have hpos : ∀ s ∈ Set.uIcc a t, 0 < s := fun s hs => by
    rcases Set.mem_uIcc.1 hs with h | h
    · linarith [h.1]
    · linarith [h.1, h.2]
  have h1 : ∫ s in a..t, ((max s a)⁻¹) ^ 2 = ∫ s in a..t, (s ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : a ≤ s := by
      rcases Set.mem_uIcc.1 hs with h | h
      · exact h.1
      · linarith [h.1, h.2]
    show ((max s a)⁻¹) ^ 2 = (s ^ 2)⁻¹
    rw [max_eq_left hs', inv_pow]
  have h2 : ∫ s in a..t, (s ^ 2)⁻¹ = (-t⁻¹) - (-a⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -s⁻¹) (fun s hs => ?_)
      ?_
    · have h := (hasDerivAt_inv (hpos s hs).ne').neg
      rw [neg_neg] at h
      exact h
    · refine ContinuousOn.intervalIntegrable ?_
      exact ((continuous_pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (hpos s hs).ne')
  rw [recipExt, h1, h2]
  ring

/-! ### The targets -/

/-- **The strong closure lemma** (infrastructure for `ext:sobolev-chain-rule`, no graph node): if
`H¹` pairs `(f_j, F_j)` converge in `L²(𝕋ⁿ)`, both components, to a periodic square integrable
pair `(f₀, F₀)`, then `F₀` is the weak gradient of `f₀`. Route: `hasWeakGradient_of_tendsto`
(`Torus/WeakCompactness`), with the weak limits supplied by
`tendsto_integral_mul_of_tendsto_torusL2Norm` and
`tendsto_integral_mul_inner_of_tendsto_torusL2Norm` (`Torus/H1Limits`). -/
theorem hasWeakGradient_of_tendsto_torusL2Norm {f : ℕ → Vec n → ℝ} {F : ℕ → Vec n → Vec n}
    (hf : ∀ j, IsPeriodicH1With (f j) (F j)) {f₀ : Vec n → ℝ} {F₀ : Vec n → Vec n}
    (hper : IsPeriodic f₀) (hDper : IsPeriodic F₀) (h₀ : MemLp f₀ 2 torusVolume)
    (hD₀ : MemLp F₀ 2 torusVolume)
    (hlim : Tendsto (fun j => torusL2Norm (fun x => f j x - f₀ x)) atTop (𝓝 0))
    (hDlim : Tendsto (fun j => torusL2Norm (fun x => F j x - F₀ x)) atTop (𝓝 0)) :
    HasWeakGradient f₀ F₀ := by
  refine hasWeakGradient_of_tendsto hf hper hDper h₀ hD₀ (fun g hg => ?_) (fun G hG => ?_)
  · simpa only [mul_comm] using tendsto_integral_mul_of_tendsto_torusL2Norm hg hlim
  · have hc : Tendsto (fun _ : ℕ => torusL2Norm (fun x => G x - G x)) atTop (𝓝 0) := by
      have h0 : torusL2Norm (fun x => G x - G x) = 0 := by
        show eLpNorm (fun x => G x - G x) 2 torusVolume = 0
        simp
      simp only [h0]
      exact tendsto_const_nhds
    have h := tendsto_integral_mul_inner_of_tendsto_torusL2Norm (a := fun _ => (1 : ℝ))
      (memLp_top_const 1) hD₀ hG hDlim hc
    simpa only [one_mul] using h

/-- **The chain rule for a `C¹` outer function** (`ext:sobolev-chain-rule`, first conjunct, for
`G ∈ C¹(ℝ)` with `|G'| ≤ L`; PARTIAL): for `(w, Dw) ∈ H¹(𝕋ⁿ)`, `G ∘ w ∈ H¹(𝕋ⁿ)` with
`∇(G ∘ w) = G'(w) ∇w`. Its use sites are the reciprocal (l.3860–3861, through its `C¹`
extension) and the approximants of the positive part (`Torus/H1Truncation`). Route: the approximants
`v_N` of the density lemma (`IsPeriodicH1With.exists_tendsto_h1Norm_sub`), an a.e. convergent
subsequence (`exists_strictMono_ae_tendsto_of_torusL2Norm`), `gradient_comp` for the smooth
compositions, the Lipschitz bound for `G ∘ v_N → G ∘ w`, dominated convergence for
`(G'(v_N) − G'(w)) Dw → 0`, and the strong closure lemma. -/
theorem IsPeriodicH1With.comp_contDiff {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {L : ℝ}
    (hL : ∀ t, |deriv G t| ≤ L) {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) :
    IsPeriodicH1With (fun x => G (w x)) (fun x => deriv G (w x) • Dw x) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hwp := hw.1
  have hDwp := hw.2.1
  have hwL := hw.2.2.1
  have hDwL := hw.2.2.2.1
  -- the limit pair is periodic and square integrable
  have hper : IsPeriodic fun x => G (w x) := fun z x => by simp only [hwp z x]
  have hDper : IsPeriodic fun x => deriv G (w x) • Dw x := fun z x => by
    simp only [hwp z x, hDwp z x]
  have hGw_meas : AEStronglyMeasurable (fun x => G (w x)) torusVolume :=
    hG.continuous.comp_aestronglyMeasurable hwL.aestronglyMeasurable
  have hG'w_meas : AEStronglyMeasurable (fun x => deriv G (w x)) torusVolume :=
    hG'c.comp_aestronglyMeasurable hwL.aestronglyMeasurable
  have hGwL : MemLp (fun x => G (w x)) 2 torusVolume := by
    have h1 : MemLp (fun _ : Vec n => |G 0|) 2 torusVolume := memLp_const _
    have h2 : MemLp (fun x => L * ‖w x‖) 2 torusVolume := hwL.norm.const_mul L
    have hb : MemLp (fun x => |G 0| + L * ‖w x‖) 2 torusVolume := h1.add h2
    refine hb.mono hGw_meas (ae_of_all _ fun x => ?_)
    have h := abs_sub_le_of_abs_deriv_le hG hL (w x) 0
    rw [sub_zero] at h
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hL0 (norm_nonneg _))),
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc |G (w x)| = |(G (w x) - G 0) + G 0| := by rw [sub_add_cancel]
      _ ≤ |G (w x) - G 0| + |G 0| := abs_add_le _ _
      _ ≤ |G 0| + L * |w x| := by linarith
  have hDGL : MemLp (fun x => deriv G (w x) • Dw x) 2 torusVolume := by
    refine (hDwL.const_smul L).mono (hG'w_meas.smul hDwL.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0]
    exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
  refine ⟨hper, hDper, hGwL, hDGL, ?_⟩
  -- approximants and an a.e. convergent subsequence
  obtain ⟨v, hv, hv_per, -, hv_lim⟩ :=
    IsPeriodicH1With.exists_tendsto_h1Norm_sub hw
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  obtain ⟨ns, hns, hae⟩ := exists_strictMono_ae_tendsto_of_torusL2Norm h0
  have h0' := h0.comp hns.tendsto_atTop
  have h1' := h1.comp hns.tendsto_atTop
  -- the smooth compositions are `H¹` pairs with their classical gradients
  have hvC1 : ∀ i, ContDiff ℝ 1 (v (ns i)) := fun i => (hv (ns i)).of_le (by simp)
  have hcomp : ∀ i, IsPeriodicH1With (fun x => G (v (ns i) x))
      (∇ fun x => G (v (ns i) x)) := fun i =>
    isPeriodicH1With_gradient (hG.comp (hvC1 i)) fun z x => by simp only [hv_per (ns i) z x]
  have hgrad : ∀ i x, ∇ (fun y => G (v (ns i) y)) x = deriv G (v (ns i) x) • ∇ (v (ns i)) x :=
    fun i x => gradient_comp ((hG.differentiable one_ne_zero) _)
      ((hvC1 i).differentiable one_ne_zero x)
  refine hasWeakGradient_of_tendsto_torusL2Norm hcomp hper hDper hGwL hDGL ?_ ?_
  · -- `G ∘ v_i → G ∘ w` in `L²`, by the Lipschitz bound
    have hbd : ∀ i, torusL2Norm (fun x => G (v (ns i) x) - G (w x)) ≤
        ENNReal.ofReal L * torusL2Norm (fun x => v (ns i) x - w x) := by
      intro i
      have hmeas : AEStronglyMeasurable (fun x => G (v (ns i) x) - G (w x)) torusVolume :=
        ((hG.continuous.comp (hv (ns i)).continuous).aestronglyMeasurable).sub hGw_meas
      calc torusL2Norm (fun x => G (v (ns i) x) - G (w x))
          ≤ eLpNorm (fun x => L • (v (ns i) x - w x)) 2 torusVolume := by
            refine eLpNorm_mono hmeas fun x => ?_
            rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hL0]
            exact abs_sub_le_of_abs_deriv_le hG hL _ _
        _ = ENNReal.ofReal L * torusL2Norm (fun x => v (ns i) x - w x) := by
            rw [show (fun x => L • (v (ns i) x - w x)) = L • fun x => v (ns i) x - w x from rfl,
              eLpNorm_const_smul, Real.enorm_eq_ofReal hL0]
            rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      hbd
    simpa using ENNReal.Tendsto.const_mul h0' (Or.inr ENNReal.ofReal_ne_top)
  · -- `G'(v_i) ∇v_i → G'(w) Dw` in `L²`: split
    simp only [hgrad]
    have hsplit : ∀ i, torusL2Norm (fun x => deriv G (v (ns i) x) • ∇ (v (ns i)) x -
        deriv G (w x) • Dw x) ≤
          ENNReal.ofReal L * torusL2Norm (fun x => ∇ (v (ns i)) x - Dw x) +
            eLpNorm (fun x => (deriv G (v (ns i) x) - deriv G (w x)) • Dw x) 2 torusVolume := by
      intro i
      have hgv : Continuous (∇ (v (ns i))) := continuous_gradient (hvC1 i)
      have hG'v : Continuous fun x => deriv G (v (ns i) x) := hG'c.comp (hv (ns i)).continuous
      have e : (fun x => deriv G (v (ns i) x) • ∇ (v (ns i)) x - deriv G (w x) • Dw x) =
          (fun x => deriv G (v (ns i) x) • (∇ (v (ns i)) x - Dw x)) +
            fun x => (deriv G (v (ns i) x) - deriv G (w x)) • Dw x := by
        funext x
        simp only [Pi.add_apply, smul_sub, sub_smul]
        abel
      show eLpNorm (fun x => deriv G (v (ns i) x) • ∇ (v (ns i)) x - deriv G (w x) • Dw x) 2
          torusVolume ≤ ENNReal.ofReal L * eLpNorm (fun x => ∇ (v (ns i)) x - Dw x) 2 torusVolume +
            eLpNorm (fun x => (deriv G (v (ns i) x) - deriv G (w x)) • Dw x) 2 torusVolume
      rw [e]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add_left ?_ _)
      calc eLpNorm (fun x => deriv G (v (ns i) x) • (∇ (v (ns i)) x - Dw x)) 2 torusVolume
          ≤ eLpNorm (fun x => L • (∇ (v (ns i)) x - Dw x)) 2 torusVolume := by
            refine eLpNorm_mono (hG'v.aestronglyMeasurable.smul
              (hgv.aestronglyMeasurable.sub hDwL.aestronglyMeasurable)) fun x => ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0]
            exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
        _ = ENNReal.ofReal L * eLpNorm (fun x => ∇ (v (ns i)) x - Dw x) 2 torusVolume := by
            rw [show (fun x => L • (∇ (v (ns i)) x - Dw x)) =
              L • fun x => ∇ (v (ns i)) x - Dw x from rfl, eLpNorm_const_smul,
              Real.enorm_eq_ofReal hL0]
    have hA : Tendsto (fun i => ENNReal.ofReal L *
        torusL2Norm (fun x => ∇ (v (ns i)) x - Dw x)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h1' (Or.inr ENNReal.ofReal_ne_top)
    -- dominated convergence for `(G'(v_i) − G'(w)) Dw`
    have hB : Tendsto (fun i => eLpNorm (fun x => (deriv G (v (ns i) x) - deriv G (w x)) •
        Dw x) 2 torusVolume) atTop (𝓝 0) := by
      have hmem : ∀ i, MemLp (fun x => (deriv G (v (ns i) x) - deriv G (w x)) • Dw x) 2
          torusVolume := by
        intro i
        refine (hDwL.const_smul (2 * L)).mono
          (((hG'c.comp (hv (ns i)).continuous).aestronglyMeasurable.sub
            hG'w_meas).smul hDwL.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        rw [Pi.smul_apply, norm_smul, norm_smul,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * L),
          Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc |deriv G (v (ns i) x) - deriv G (w x)|
            ≤ |deriv G (v (ns i) x)| + |deriv G (w x)| := abs_sub _ _
          _ ≤ 2 * L := by linarith [hL (v (ns i) x), hL (w x)]
      simp_rw [fun i => eLpNorm_eq_ofReal_sqrt_vec (hmem i)]
      rw [← ENNReal.ofReal_zero, ← Real.sqrt_zero]
      refine ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp ?_)
      have hint : Integrable (fun x => (2 * L) ^ 2 * ‖Dw x‖ ^ 2) torusVolume :=
        ((memLp_two_iff_integrable_sq_norm hDwL.aestronglyMeasurable).1 hDwL).const_mul _
      have h := tendsto_integral_of_dominated_convergence
        (F := fun i x => ‖(deriv G (v (ns i) x) - deriv G (w x)) • Dw x‖ ^ 2)
        (f := fun _ => (0 : ℝ)) (fun x => (2 * L) ^ 2 * ‖Dw x‖ ^ 2)
        (fun i => ((hmem i).aestronglyMeasurable.norm.pow 2)) hint
        (fun i => ae_of_all _ fun x => ?_) ?_
      · simpa using h
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [Real.norm_eq_abs, sq_abs]
        have h1 : |deriv G (v (ns i) x) - deriv G (w x)| ≤ 2 * L := by
          calc |deriv G (v (ns i) x) - deriv G (w x)|
              ≤ |deriv G (v (ns i) x)| + |deriv G (w x)| := abs_sub _ _
            _ ≤ 2 * L := by linarith [hL (v (ns i) x), hL (w x)]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · filter_upwards [hae] with x hx
        have h2 : Tendsto (fun i => deriv G (v (ns i) x) - deriv G (w x)) atTop
            (𝓝 (deriv G (w x) - deriv G (w x))) :=
          ((hG'c.tendsto _).comp hx).sub_const _
        rw [sub_self] at h2
        have h3 := ((h2.smul_const (Dw x)).norm.pow 2)
        simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      hsplit
    simpa using hA.add hB

/-- **The chain rule for a `C¹` outer function on `𝓘_b`** (`ext:sobolev-chain-rule`, first
conjunct, PARTIAL): if `w ∈ 𝓘_b`, then `G ∘ w ∈ 𝓘_b`, since `b·(G'(w) ∇w) = G'(w) b·∇w = 0`
almost everywhere. Route: the previous target and `inner_smul_right`. -/
theorem IsFirstIntegral.comp_contDiff {b : Vec n → Vec n} {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {L : ℝ} (hL : ∀ t, |deriv G t| ≤ L) {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsFirstIntegral b w Dw) :
    IsFirstIntegral b (fun x => G (w x)) (fun x => deriv G (w x) • Dw x) := by
  refine ⟨IsPeriodicH1With.comp_contDiff hG hL hw.1, ?_⟩
  filter_upwards [hw.2] with x hx
  rw [inner_smul_right, hx, mul_zero]

/-- **The bounded product rule** (`ext:sobolev-chain-rule`, third conjunct): for `f, g` in
`H¹(𝕋ⁿ) ∩ L^∞`, `f g ∈ H¹(𝕋ⁿ)` with `∇(f g) = f ∇g + g ∇f`; the bound `|f g| ≤ M²` is immediate.
Its use sites are `T_{kΛ}(u)/w` (l.3862–3869), `T_k(θ)²/2` (l.3890–3891) and `u₀²` (l.4065–4067,
the "chain rule" there is this product rule). Route: `IsPeriodicH1With.hasWeakGradient_mul`
(`ext:sobolev-product-rule-H1`, `Torus/H1ProductRule`) for the weak gradient, and the bounds for the
two `L²` memberships. -/
theorem IsPeriodicH1With.mul_of_bounded {f g : Vec n → ℝ} {Df Dg : Vec n → Vec n}
    (hf : IsPeriodicH1With f Df) (hg : IsPeriodicH1With g Dg) {M : ℝ}
    (hfM : ∀ᵐ x ∂torusVolume, |f x| ≤ M) (hgM : ∀ᵐ x ∂torusVolume, |g x| ≤ M) :
    IsPeriodicH1With (fun x => f x * g x) (fun x => f x • Dg x + g x • Df x) := by
  obtain ⟨hp1, hp2, -, -, hwg⟩ := hf.hasWeakGradient_mul hg
  refine ⟨hp1, hp2, ?_, ?_, hwg⟩
  · refine (hg.2.2.1.const_mul M).mono
      (hf.2.2.1.aestronglyMeasurable.mul hg.2.2.1.aestronglyMeasurable) ?_
    filter_upwards [hfM] with x hx
    have hM : 0 ≤ M := (abs_nonneg _).trans hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · have h1 : MemLp (fun x => f x • Dg x) 2 torusVolume := by
      refine (hg.2.2.2.1.const_smul M).mono
        (hf.2.2.1.aestronglyMeasurable.smul hg.2.2.2.1.aestronglyMeasurable) ?_
      filter_upwards [hfM] with x hx
      have hM : 0 ≤ M := (abs_nonneg _).trans hx
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have h2 : MemLp (fun x => g x • Df x) 2 torusVolume := by
      refine (hf.2.2.2.1.const_smul M).mono
        (hg.2.2.1.aestronglyMeasurable.smul hf.2.2.2.1.aestronglyMeasurable) ?_
      filter_upwards [hgM] with x hx
      have hM : 0 ≤ M := (abs_nonneg _).trans hx
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    exact h1.add h2

/-- **The bounded product rule on `𝓘_b`** (`ext:sobolev-chain-rule`, third conjunct): the product
of two bounded first integrals is a first integral, since `b·(f ∇g + g ∇f) = 0` almost everywhere
(l.3867 and l.3894–3896). Route: the previous target, `inner_add_right` and `inner_smul_right`. -/
theorem IsFirstIntegral.mul_of_bounded {b : Vec n → Vec n} {f g : Vec n → ℝ}
    {Df Dg : Vec n → Vec n} (hf : IsFirstIntegral b f Df) (hg : IsFirstIntegral b g Dg) {M : ℝ}
    (hfM : ∀ᵐ x ∂torusVolume, |f x| ≤ M) (hgM : ∀ᵐ x ∂torusVolume, |g x| ≤ M) :
    IsFirstIntegral b (fun x => f x * g x) (fun x => f x • Dg x + g x • Df x) := by
  refine ⟨IsPeriodicH1With.mul_of_bounded hf.1 hg.1 hfM hgM, ?_⟩
  filter_upwards [hf.2, hg.2] with x hx hy
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, mul_zero, mul_zero, add_zero]

/-- **The reciprocal** (`ext:sobolev-chain-rule`, first conjunct at its use site l.3860–3861,
where `t ↦ 1/t` is Lipschitz on `[Λ⁻¹, ∞)`): if `w ≥ a > 0` almost everywhere on the cell, then
`w⁻¹ ∈ H¹(𝕋ⁿ)` with `∇(w⁻¹) = −w⁻² ∇w`; the bound `w⁻¹ ≤ a⁻¹` is immediate. Route: the `C¹`
chain rule at the `C¹` extension `R_a(t) = a⁻¹ − ∫ₐᵗ max(s, a)⁻² ds` of `1/t` from `[a, ∞)`
(`|R_a'| ≤ a⁻²`; `R_a(t) = t⁻¹` for `t ≥ a` by the fundamental theorem of calculus), then
`IsPeriodicH1With.congr_ae` with periodic targets. -/
theorem IsPeriodicH1With.inv_of_le {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) {a : ℝ} (ha : 0 < a) (hwa : ∀ᵐ x ∂torusVolume, a ≤ w x) :
    IsPeriodicH1With (fun x => (w x)⁻¹) (fun x => -((w x) ^ 2)⁻¹ • Dw x) := by
  have h := IsPeriodicH1With.comp_contDiff (contDiff_recipExt ha)
    (abs_deriv_recipExt_le ha) hw
  refine h.congr_ae (fun z x => by simp only [hw.1 z x]) (fun z x => by
    simp only [hw.1 z x, hw.2.1 z x]) ?_ ?_
  · filter_upwards [hwa] with x hx
    exact (recipExt_eq ha hx).symm
  · filter_upwards [hwa] with x hx
    simp only [deriv_recipExt ha, max_eq_left hx, inv_pow]

/-- **The reciprocal on `𝓘_b`** (`ext:sobolev-chain-rule`, at l.3860–3861): if `w ∈ 𝓘_b` and
`w ≥ a > 0` almost everywhere on the cell, then `w⁻¹ ∈ 𝓘_b`. Route: the previous target and
`inner_smul_right`. -/
theorem IsFirstIntegral.inv_of_le {b : Vec n → Vec n} {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsFirstIntegral b w Dw) {a : ℝ} (ha : 0 < a) (hwa : ∀ᵐ x ∂torusVolume, a ≤ w x) :
    IsFirstIntegral b (fun x => (w x)⁻¹) (fun x => -((w x) ^ 2)⁻¹ • Dw x) := by
  refine ⟨IsPeriodicH1With.inv_of_le hw.1 ha hwa, ?_⟩
  filter_upwards [hw.2] with x hx
  rw [inner_smul_right, hx, mul_zero]

end StationaryKFP
