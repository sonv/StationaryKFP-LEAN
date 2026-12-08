/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.H1ChainRule
import StationaryKFP.Torus.H1Basics
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The positive part, Stampacchia's level-set fact and the truncations `T_k`

The truncation clause (the second conjunct) of the external input
`ext:sobolev-chain-rule`, with the positive part and `T_k` also as instances of its first conjunct
(`main-ndim-projection.tex` at commit `1f1676f`, l.3854–3859 and l.3882–3889), PARTIAL together
with `Torus/H1ChainRule`:
* `IsPeriodicH1With.posPart`: `f⁺ ∈ H¹(𝕋ⁿ)` with `∇f⁺ = 1_{f>0} ∇f`;
* `IsPeriodicH1With.ae_grad_eq_zero_of_eq`: Stampacchia's fact, `∇f = 0` almost everywhere on
  every level set;
* `IsPeriodicH1With.truncate` and `IsFirstIntegral.truncate`: `T_k(f) = max(−k, min(f, k))` lies
  in `H¹(𝕋ⁿ)` (in `𝓘_b` when `f` does) with gradient `1_{|f|<k} ∇f`, for every real `k`.

Together with `Torus/H1ChainRule` these are the forms of `ext:sobolev-chain-rule` that its use sites
need: the `C¹` chain rule with bounded derivative, the reciprocal, the bounded product rule, the
positive part, Stampacchia's fact and the truncations `T_k`. The clause for a general Lipschitz `G`
is not stated and not used (PARTIAL). Route: the chain rule of `Torus/H1ChainRule` at the `C¹`
approximants `G_m(t) = ∫₀ᵗ smoothTransition(m s) ds` of `t⁺`, `L²` dominated convergence and the
strong closure lemma give the positive part; `f − c = (f − c)⁺ − (c − f)⁺` and the uniqueness of
weak gradients (`Torus/H1Basics`) give Stampacchia; `T_k(f) = f − (f − k)⁺ + (−k − f)⁺` and
Stampacchia give `T_k` for `k ≥ 0`, and `isPeriodicH1With_fun_const` for `k < 0`.

The route is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality
argument, the Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route
(Kato's inequality, the nodal lemma and the Hopf lemma), elliptic regularity, a mollifier library
or outside code. The solution `u_ε` enters only through `IsCorrectedStationaryDensity b ε u`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Private helpers -/

private theorem tendsto_eLpNorm_sub_of_dominated {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Vec n → E} {F₀ : Vec n → E} {g : Vec n → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) torusVolume) (hF₀ : AEStronglyMeasurable F₀ torusVolume)
    (hg : MemLp g 2 torusVolume) (hbd : ∀ i, ∀ᵐ x ∂torusVolume, ‖F i x - F₀ x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂torusVolume, Tendsto (fun i => F i x) atTop (𝓝 (F₀ x))) :
    Tendsto (fun i => eLpNorm (fun x => F i x - F₀ x) 2 torusVolume) atTop (𝓝 0) := by
  have hmem : ∀ i, MemLp (fun x => F i x - F₀ x) 2 torusVolume := fun i =>
    hg.mono ((hF i).sub hF₀) (by
      filter_upwards [hbd i] with x hx
      exact hx.trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le))
  have he : ∀ i, eLpNorm (fun x => F i x - F₀ x) 2 torusVolume =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖F i x - F₀ x‖ ^ 2 ∂torusVolume)) := fun i => by
    rw [← eLpNorm_norm _ (hmem i).aestronglyMeasurable]
    exact eLpNorm_two_eq_ofReal_sqrt_integral_sq (hmem i).norm
  simp_rw [he]
  rw [← ENNReal.ofReal_zero, ← Real.sqrt_zero]
  refine ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp ?_)
  have h := tendsto_integral_of_dominated_convergence
    (F := fun i x => ‖F i x - F₀ x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun x => g x ^ 2)
    (fun i => (hmem i).aestronglyMeasurable.norm.pow 2) hg.integrable_sq
    (fun i => by
      filter_upwards [hbd i] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (by
      filter_upwards [hlim] with x hx
      have h1 := ((hx.sub_const (F₀ x)).norm.pow 2)
      simpa using h1)
  simpa using h

private noncomputable def posApprox (m : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition ((m : ℝ) * s)

private theorem continuous_smoothTransition_mul (m : ℕ) :
    Continuous fun s : ℝ => Real.smoothTransition ((m : ℝ) * s) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)

private theorem hasDerivAt_posApprox (m : ℕ) (t : ℝ) :
    HasDerivAt (posApprox m) (Real.smoothTransition ((m : ℝ) * t)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_smoothTransition_mul m).intervalIntegrable _ _)
    ((continuous_smoothTransition_mul m).stronglyMeasurableAtFilter _ _)
    (continuous_smoothTransition_mul m).continuousAt

private theorem deriv_posApprox (m : ℕ) :
    deriv (posApprox m) = fun t => Real.smoothTransition ((m : ℝ) * t) :=
  funext fun t => (hasDerivAt_posApprox m t).deriv

private theorem contDiff_posApprox (m : ℕ) : ContDiff ℝ 1 (posApprox m) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_posApprox m t).differentiableAt, ?_⟩
  rw [deriv_posApprox]
  exact continuous_smoothTransition_mul m

private theorem abs_deriv_posApprox_le (m : ℕ) (t : ℝ) : |deriv (posApprox m) t| ≤ 1 := by
  rw [deriv_posApprox, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem tendsto_deriv_posApprox (t : ℝ) :
    Tendsto (fun m : ℕ => deriv (posApprox m) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  simp only [deriv_posApprox]
  split_ifs with ht
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
    filter_upwards [eventually_ge_atTop M] with m hm
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    have h1 : 1 / t < m := lt_of_lt_of_le hM (by exact_mod_cast hm)
    rw [div_lt_iff₀ ht] at h1
    linarith
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
    refine (Real.smoothTransition.zero_of_nonpos ?_).symm
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (not_lt.1 ht)

private theorem abs_posApprox_le (m : ℕ) (t : ℝ) : |posApprox m t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun s => Real.smoothTransition ((m : ℝ) * s)) fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  rw [one_mul, sub_zero] at h
  exact h

private theorem tendsto_posApprox (t : ℝ) :
    Tendsto (fun m : ℕ => posApprox m t) atTop (𝓝 (max t 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht]
    refine tendsto_const_nhds.congr (fun m => ?_)
    show 0 = ∫ s in (0 : ℝ)..t, Real.smoothTransition ((m : ℝ) * s)
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · refine Real.smoothTransition.zero_of_nonpos ?_
      have : s ≤ 0 := by
        rcases Set.mem_uIcc.1 hs with h | h
        · linarith [h.2]
        · exact h.2
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) this
  · rw [max_eq_left ht.le]
    -- `t − 1/m ≤ G_m(t) ≤ t` once `1/m ≤ t`
    have hle : ∀ m : ℕ, posApprox m t ≤ t := fun m => (le_abs_self _).trans
      ((abs_posApprox_le m t).trans (abs_of_pos ht).le)
    have hge : ∀ m : ℕ, 0 < m → 1 / (m : ℝ) ≤ t → t - 1 / m ≤ posApprox m t := by
      intro m hm hmt
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hc := continuous_smoothTransition_mul m
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 (1 / m))
        (hc.intervalIntegrable (μ := volume) (1 / m) t)
      have h2 : ∫ s in (1 / (m : ℝ))..t, Real.smoothTransition ((m : ℝ) * s) = t - 1 / m := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
        · simp
        · refine Real.smoothTransition.one_of_one_le ?_
          have hs' : 1 / (m : ℝ) ≤ s := by
            rcases Set.mem_uIcc.1 hs with h | h
            · exact h.1
            · linarith [h.1, h.2]
          rw [div_le_iff₀ hmpos] at hs'
          linarith
      have h1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / m), Real.smoothTransition ((m : ℝ) * s) :=
        intervalIntegral.integral_nonneg (by positivity) fun s _ => Real.smoothTransition.nonneg _
      show t - 1 / m ≤ ∫ s in (0 : ℝ)..t, Real.smoothTransition ((m : ℝ) * s)
      rw [← hsplit, h2]
      linarith
    have hlow : Tendsto (fun m : ℕ => t - 1 / (m : ℝ)) atTop (𝓝 t) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_sub t
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall hle)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
    filter_upwards [eventually_ge_atTop (M + 1)] with m hm
    have hm0 : 0 < m := by omega
    refine hge m hm0 ?_
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [div_le_iff₀ hmpos]
    have h1 : 1 / t < m := lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ m))
    rw [div_lt_iff₀ ht] at h1
    linarith

/-! ### The targets -/

/-- **The positive part** (`ext:sobolev-chain-rule`, the truncation clause at `T(t) = t⁺`, the
building block of `T_k`): for `(f, Df) ∈ H¹(𝕋ⁿ)`, `f⁺ ∈ H¹(𝕋ⁿ)` with `∇f⁺ = 1_{f>0} ∇f`. Route:
the chain rule `IsPeriodicH1With.comp_contDiff` at `G_m(t) = ∫₀ᵗ smoothTransition(m s) ds`
(`0 ≤ G_m' ≤ 1`, `G_m' → 1_{(0,∞)}` pointwise, `|G_m(t)| ≤ |t|`, `G_m(t) → t⁺`), `L²` dominated
convergence on the cell for both components, and `hasWeakGradient_of_tendsto_torusL2Norm`. -/
theorem IsPeriodicH1With.posPart {f : Vec n → ℝ} {Df : Vec n → Vec n}
    (hf : IsPeriodicH1With f Df) :
    IsPeriodicH1With (fun x => max (f x) 0) (fun x => if 0 < f x then Df x else 0) := by
  have happ : ∀ m, IsPeriodicH1With (fun x => posApprox m (f x))
      (fun x => deriv (posApprox m) (f x) • Df x) := fun m =>
    IsPeriodicH1With.comp_contDiff (contDiff_posApprox m) (abs_deriv_posApprox_le m) hf
  have hper : IsPeriodic fun x => max (f x) 0 := fun z x => by simp only [hf.1 z x]
  have hDper : IsPeriodic fun x => if 0 < f x then Df x else 0 := fun z x => by
    simp only [hf.1 z x, hf.2.1 z x]
  have hfm : AEStronglyMeasurable f torusVolume := hf.2.2.1.aestronglyMeasurable
  have hDm : AEStronglyMeasurable Df torusVolume := hf.2.2.2.1.aestronglyMeasurable
  have hposm : AEStronglyMeasurable (fun x => max (f x) 0) torusVolume :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hfm
  have hindm : AEStronglyMeasurable (fun x => if 0 < f x then Df x else 0) torusVolume := by
    have hs : MeasurableSet {x : Vec n | 0 < hfm.mk f x} :=
      measurableSet_lt measurable_const hfm.stronglyMeasurable_mk.measurable
    refine (hDm.indicator hs).congr ?_
    filter_upwards [hfm.ae_eq_mk] with x hx
    simp only [Set.indicator, Set.mem_ofPred_eq, hx]
  have hposL : MemLp (fun x => max (f x) 0) 2 torusVolume :=
    hf.2.2.1.mono hposm (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h]; exact abs_nonneg _
      · rw [max_eq_left h]; exact le_abs_self _)
  have hindL : MemLp (fun x => if 0 < f x then Df x else 0) 2 torusVolume :=
    hf.2.2.2.1.mono hindm (ae_of_all _ fun x => by
      split_ifs
      · exact le_rfl
      · simp)
  refine ⟨hper, hDper, hposL, hindL, ?_⟩
  refine hasWeakGradient_of_tendsto_torusL2Norm happ hper hDper hposL hindL ?_ ?_
  · refine tendsto_eLpNorm_sub_of_dominated (g := fun x => 2 * ‖f x‖)
      (fun m => (contDiff_posApprox m).continuous.comp_aestronglyMeasurable hfm) hposm
      (hf.2.2.1.norm.const_mul 2) (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => tendsto_posApprox (f x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_posApprox_le m (f x)
    have h2 : |max (f x) 0| ≤ |f x| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h]; exact abs_nonneg _
      · rw [max_eq_left h]; exact le_abs_self _
    linarith [abs_sub (posApprox m (f x)) (max (f x) 0)]
  · refine tendsto_eLpNorm_sub_of_dominated (g := fun x => ‖Df x‖)
      (fun m => ((contDiff_posApprox m).continuous_deriv le_rfl).comp_aestronglyMeasurable hfm
        |>.smul hDm) hindm hf.2.2.2.1.norm (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · have hd0 := Real.smoothTransition.nonneg ((m : ℝ) * f x)
      have hd1 := Real.smoothTransition.le_one ((m : ℝ) * f x)
      rw [deriv_posApprox]
      split_ifs
      · rw [show Real.smoothTransition ((m : ℝ) * f x) • Df x - Df x =
            (Real.smoothTransition ((m : ℝ) * f x) - 1) • Df x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
        exact mul_le_of_le_one_left (norm_nonneg _) hd1
    · have h := (tendsto_deriv_posApprox (f x)).smul_const (Df x)
      split_ifs at h ⊢ <;> simpa using h

/-- **Stampacchia's level-set fact** (`ext:sobolev-chain-rule`, second conjunct: "`∇f = 0` a.e.
on level sets"; used for `T_{kΛ}` at l.3857–3858 and `T_k` at l.3884–3885): for
`(f, Df) ∈ H¹(𝕋ⁿ)` and every `c ∈ ℝ`, `Df = 0` almost everywhere on `{f = c}`, on `ℝⁿ`. Route:
`f − c = (f − c)⁺ − (c − f)⁺`, the previous target twice, the uniqueness of weak gradients
(`HasWeakGradient.ae_eq`), and periodicity to pass from the cell to `ℝⁿ`. -/
theorem IsPeriodicH1With.ae_grad_eq_zero_of_eq {f : Vec n → ℝ} {Df : Vec n → Vec n}
    (hf : IsPeriodicH1With f Df) (c : ℝ) : ∀ᵐ x, f x = c → Df x = 0 := by
  have hcell : ∀ᵐ x ∂torusVolume, f x = c → Df x = 0 := by
    have hg : IsPeriodicH1With (fun x => f x - c) (fun x => Df x - 0) :=
      hf.sub (isPeriodicH1With_fun_const c)
    have hg' : IsPeriodicH1With (fun x => -(f x - c)) (fun x => -(Df x - 0)) := hg.neg
    have hp := IsPeriodicH1With.posPart hg
    have hn := IsPeriodicH1With.posPart hg'
    have hdiff := hp.sub hn
    -- `g = g⁺ − (−g)⁺`
    have hfun : (fun x => max (f x - c) 0 - max (-(f x - c)) 0) = fun x => f x - c := by
      funext x
      rcases le_total (f x - c) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hw : HasWeakGradient (fun x => f x - c) fun x =>
        (if 0 < f x - c then Df x - 0 else 0) - (if 0 < -(f x - c) then -(Df x - 0) else 0) := by
      have := hdiff.2.2.2.2
      rwa [hfun] at this
    have hae := HasWeakGradient.ae_eq hg.2.2.2.2 hw hg.locallyIntegrable_grad
      hdiff.locallyIntegrable_grad
    have hae' : ∀ᵐ x ∂torusVolume, Df x - 0 =
        (if 0 < f x - c then Df x - 0 else 0) - (if 0 < -(f x - c) then -(Df x - 0) else 0) :=
      ae_restrict_of_ae hae
    filter_upwards [hae'] with x hx hfx
    have h1 : ¬ (0 < f x - c) := by rw [hfx, sub_self]; exact lt_irrefl 0
    have h2 : ¬ (0 < -(f x - c)) := by rw [hfx, sub_self, neg_zero]; exact lt_irrefl 0
    simp only [h1, h2, ite_false, sub_zero] at hx
    exact hx
  exact ae_of_ae_torusVolume (P := fun x => f x = c → Df x = 0)
    (fun z x => by simp only [hf.1 z x, hf.2.1 z x]) hcell

/-- **The truncation `T_k(f) = max(−k, min(f, k))`** (`ext:sobolev-chain-rule`, second conjunct:
"`∇T_k(f) = ∇f` a.e. on `{|f| < k}` and `0` a.e. on the complement"; the form of
`lem:limit-uniqueness`, l.3854–3859 and l.3882–3885): for `(f, Df) ∈ H¹(𝕋ⁿ)` and every real `k`,
`T_k(f) ∈ H¹(𝕋ⁿ)` with gradient `1_{|f|<k} ∇f`; the bound `|T_k(f)| ≤ k` (for `k ≥ 0`) is
immediate. For `k < 0`, `T_k(f) = −k` is constant and `{|f| < k}` is empty. Route: for `k ≥ 0`,
`T_k(f) = f − (f − k)⁺ + (−k − f)⁺` (the positive part twice, `IsPeriodicH1With.add` and
`.sub`), then Stampacchia at the levels `±k` and `IsPeriodicH1With.congr_ae`; for `k < 0`,
`isPeriodicH1With_fun_const`. -/
theorem IsPeriodicH1With.truncate {f : Vec n → ℝ} {Df : Vec n → Vec n}
    (hf : IsPeriodicH1With f Df) (k : ℝ) :
    IsPeriodicH1With (fun x => max (-k) (min (f x) k))
      (fun x => if |f x| < k then Df x else 0) := by
  rcases lt_or_ge k 0 with hk | hk
  · refine (isPeriodicH1With_fun_const (-k)).congr_ae
      (fun z x => by simp only [hf.1 z x]) (fun z x => by simp only [hf.1 z x, hf.2.1 z x])
      (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · show max (-k) (min (f x) k) = -k
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · have hn : ¬ |f x| < k := fun h => absurd ((abs_nonneg _).trans_lt h) (not_lt.2 hk.le)
      show (if |f x| < k then Df x else 0) = 0
      simp only [hn, ↓reduceIte]
  · have hcst : IsPeriodicH1With (fun _ : Vec n => k) (fun _ => 0) :=
      isPeriodicH1With_fun_const k
    have h1 := IsPeriodicH1With.posPart (hf.sub hcst)
    have h2 := IsPeriodicH1With.posPart ((hf.neg).sub hcst)
    have hsum := (hf.sub h1).add h2
    have hfun : (fun x => (f x - max (f x - k) 0) + max (-f x - k) 0) =
        fun x => max (-k) (min (f x) k) := by
      funext x
      by_cases ha : f x - k ≤ 0 <;> by_cases hb : -f x - k ≤ 0
      · rw [max_eq_right ha, max_eq_right hb, min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_right ha, max_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right hb, min_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · exfalso
        linarith
    rw [hfun] at hsum
    -- correct the gradient on the level sets `{f = ±k}` (Stampacchia)
    refine hsum.congr_ae (fun z x => by simp only [hf.1 z x]) (fun z x => by
      simp only [hf.1 z x, hf.2.1 z x]) (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [ae_restrict_of_ae (IsPeriodicH1With.ae_grad_eq_zero_of_eq hf k),
      ae_restrict_of_ae (IsPeriodicH1With.ae_grad_eq_zero_of_eq hf (-k))] with x hkx hmkx
    by_cases hlt : |f x| < k
    · have ha : ¬ (0 < f x - k) := by
        have := (abs_lt.1 hlt).2; linarith
      have hb : ¬ (0 < -f x - k) := by
        have := (abs_lt.1 hlt).1; linarith
      simp only [hlt, ha, hb, ite_true, ite_false, sub_zero, add_zero]
    · simp only [hlt, ite_false]
      have hge : k ≤ f x ∨ f x ≤ -k := by
        rcases le_or_gt k (f x) with h | h
        · exact Or.inl h
        · right
          by_contra h'
          exact hlt (abs_lt.2 ⟨by linarith, h⟩)
      rcases hge with h | h
      · rcases h.lt_or_eq with h' | h'
        · have ha : 0 < f x - k := by linarith
          have hb : ¬ (0 < -f x - k) := by linarith
          simp only [ha, hb, ite_true, ite_false, sub_zero, add_zero, sub_self]
        · have hD := hkx h'.symm
          have ha : ¬ (0 < f x - k) := by linarith
          have hb : ¬ (0 < -f x - k) := by linarith
          simp only [ha, hb, ite_false, hD, sub_zero, add_zero]
      · rcases h.lt_or_eq with h' | h'
        · have ha : ¬ (0 < f x - k) := by linarith
          have hb : 0 < -f x - k := by linarith
          simp only [ha, hb, ite_true, ite_false, sub_zero]
          abel
        · have hD := hmkx h'
          have ha : ¬ (0 < f x - k) := by linarith
          have hb : ¬ (0 < -f x - k) := by linarith
          simp only [ha, hb, ite_false, hD, sub_zero, add_zero]

/-- **The truncation on `𝓘_b`** (`ext:sobolev-chain-rule`, second conjunct; "in particular,
`b·∇ũ = 0` almost everywhere", l.3859, and l.3889): if `f ∈ 𝓘_b`, then `T_k(f) ∈ 𝓘_b` for every
real `k`. Route: the previous target; `b·(1_{|f|<k} ∇f)` is `b·∇f` or `0`. -/
theorem IsFirstIntegral.truncate {b : Vec n → Vec n} {f : Vec n → ℝ} {Df : Vec n → Vec n}
    (hf : IsFirstIntegral b f Df) (k : ℝ) :
    IsFirstIntegral b (fun x => max (-k) (min (f x) k))
      (fun x => if |f x| < k then Df x else 0) := by
  refine ⟨IsPeriodicH1With.truncate hf.1 k, ?_⟩
  filter_upwards [hf.2] with x hx
  split_ifs
  · exact hx
  · exact inner_zero_right _

end StationaryKFP
