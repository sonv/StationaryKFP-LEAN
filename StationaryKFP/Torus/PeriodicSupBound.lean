/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.Bounded
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A sup bound for smooth periodic functions

A smooth `ℤⁿ`-periodic function `g` on `ℝⁿ`, with values in any normed space, is bounded by the
`L¹(𝕋ⁿ)` norms of its derivatives of order at most `n`
(`IsPeriodic.norm_le_sum_integral_norm_iteratedFDeriv`):
`‖g x‖ ≤ 2ⁿ ∑_{j ≤ n} ∫_{𝕋ⁿ} ‖Dʲ g‖` for every `x`, an explicit form of the embedding
`W^{n,1}(𝕋ⁿ) ⊂ C(𝕋ⁿ)`.

In one variable, a `C¹` function `F` of period `1` satisfies `‖F t‖ ≤ ∫₀¹ ‖F‖ + ∫₀¹ ‖F'‖`: the
fundamental theorem of calculus bounds `‖F t − F s‖` by `∫₀¹ ‖F'‖` for `s, t ∈ [0, 1]`, averaging
over `s ∈ (0, 1)` gives the bound for `t ∈ [0, 1]`, and periodicity extends it to every `t`. We
apply it to `Dⁱ g` along one coordinate direction `eₘ`, whose derivative `D(Dⁱ g)(·) eₘ` has norm
at most `‖Dⁱ⁺¹ g‖`, and iterate over the `n` coordinates with the marginal integrals `∫⋯∫⁻_s` of
`Mathlib.MeasureTheory.Integral.Marginal`; each coordinate costs a factor `2` and one more
derivative.

This is shared infrastructure, not a graph node. `StationaryKFP.Kinetic.FiberDomination` uses it
to dominate the derivatives of functions of the class `𝒮_M` (Definition `def:SM`,
`main-ndim-projection.tex`, commit `1f1676f`, l.1590–1597) uniformly in the position, as needed
for the claim of l.2135–2136 that `x`-differentiations and polynomial velocity moment pairings of
functions of `𝒮_M` are classical.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- One variable: a `C¹` function `F` of period `1` satisfies `‖F t‖ ≤ ∫₀¹ (‖F‖ + w)` for every
`t` and every majorant `w` of `‖F'‖`. -/
private theorem enorm_le_setLIntegral_Ioo_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F F' : ℝ → E} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF' : Continuous F') (hper : Periodic F 1) {w : ℝ → ℝ≥0∞} (hw : ∀ t, ‖F' t‖ₑ ≤ w t)
    (t : ℝ) : ‖F t‖ₑ ≤ ∫⁻ s in Ioo 0 1, (‖F s‖ₑ + w s) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hvol : volume (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F t - F s‖ₑ ≤ ∫⁻ r in Ioo 0 1, ‖F' r‖ₑ := by
    intro t ht s hs
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r)
      (hF'.intervalIntegrable s t)]
    calc ‖∫ r in s..t, F' r‖ₑ = ‖∫ r in uIoc s t, F' r‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      _ ≤ ∫⁻ r in uIoc s t, ‖F' r‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ r in Ioc 0 1, ‖F' r‖ₑ :=
          lintegral_mono_set (Ioc_subset_Ioc (le_inf hs.1 ht.1) (sup_le hs.2 ht.2))
      _ = ∫⁻ r in Ioo 0 1, ‖F' r‖ₑ := setLIntegral_congr Ioo_ae_eq_Ioc.symm
  have hmain : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F t‖ₑ ≤ (∫⁻ s in Ioo 0 1, ‖F s‖ₑ) + ∫⁻ r in Ioo 0 1, ‖F' r‖ₑ := by
    intro t ht
    calc ‖F t‖ₑ = ∫⁻ _ in Ioo (0 : ℝ) 1, ‖F t‖ₑ := by rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, (‖F s‖ₑ + ∫⁻ r in Ioo 0 1, ‖F' r‖ₑ) := by
          refine setLIntegral_mono (hFc.enorm.measurable.add_const _) fun s hs => ?_
          calc ‖F t‖ₑ = ‖F s + (F t - F s)‖ₑ := by rw [add_sub_cancel]
            _ ≤ ‖F s‖ₑ + ‖F t - F s‖ₑ := enorm_add_le _ _
            _ ≤ _ := by gcongr; exact key t ht s (Ioo_subset_Icc_self hs)
      _ = (∫⁻ s in Ioo 0 1, ‖F s‖ₑ) + ∫⁻ r in Ioo 0 1, ‖F' r‖ₑ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol, mul_one]
  have hft : F t = F (Int.fract t) := by
    rw [← Int.self_sub_floor, ← hper.sub_int_mul_eq (x := t) ⌊t⌋, mul_one]
  rw [hft]
  calc ‖F (Int.fract t)‖ₑ ≤ (∫⁻ s in Ioo 0 1, ‖F s‖ₑ) + ∫⁻ r in Ioo 0 1, ‖F' r‖ₑ :=
        hmain _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    _ = ∫⁻ s in Ioo 0 1, (‖F s‖ₑ + ‖F' s‖ₑ) := (lintegral_add_left hFc.enorm.measurable _).symm
    _ ≤ ∫⁻ s in Ioo 0 1, (‖F s‖ₑ + w s) := lintegral_mono fun s => by gcongr; exact hw s

/-- `n` variables: if `u i x ≤ ∫₀¹ (u i + u (i + 1))(x with xₘ replaced by t) dt` for every `i`,
every `x` and every coordinate `m`, then `u k ≤ 2ⁿ ∑_{j ≤ n} ∫_{(0,1)ⁿ} u (k + j)`. -/
private theorem le_two_pow_mul_sum_lintegral_pi (u : ℕ → (Fin n → ℝ) → ℝ≥0∞)
    (hu : ∀ i, Measurable (u i))
    (h1 : ∀ i (x : Fin n → ℝ) (m : Fin n),
      u i x ≤ ∫⁻ t in Ioo 0 1, (u i (update x m t) + u (i + 1) (update x m t)))
    (k : ℕ) (x : Fin n → ℝ) :
    u k x ≤ 2 ^ n * ∑ j ∈ Finset.range (n + 1),
      ∫⁻ x', u (k + j) x' ∂Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioo 0 1) := by
  set μ : Fin n → Measure ℝ := fun _ => (volume : Measure ℝ).restrict (Ioo 0 1)
  set V : ℕ → ℕ → (Fin n → ℝ) → ℝ≥0∞ :=
    fun a k x' => 2 ^ a * ∑ j ∈ Finset.range (a + 1), u (k + j) x' with hV
  have hVm : ∀ a k, Measurable (V a k) := fun a k =>
    (Finset.measurable_sum _ fun j _ => hu _).const_mul _
  have step : ∀ a k (m : Fin n), V a k ≤ ∫⋯∫⁻_{m}, V (a + 1) k ∂μ := by
    intro a k m x'
    rw [lmarginal_singleton]
    have hupd : ∀ i, Measurable fun t => u i (update x' m t) := fun i =>
      (hu i).comp (measurable_update x')
    calc V a k x' = 2 ^ a * ∑ j ∈ Finset.range (a + 1), u (k + j) x' := rfl
      _ ≤ 2 ^ a * ∑ j ∈ Finset.range (a + 1),
            ∫⁻ t in Ioo 0 1, (u (k + j) (update x' m t) + u (k + j + 1) (update x' m t)) := by
          gcongr
          exact h1 _ _ _
      _ = ∫⁻ t in Ioo 0 1, 2 ^ a * ∑ j ∈ Finset.range (a + 1),
            (u (k + j) (update x' m t) + u (k + j + 1) (update x' m t)) := by
          rw [lintegral_const_mul _ ?_, lintegral_finsetSum _ ?_]
          · exact fun j _ => (hupd _).add (hupd _)
          · exact Finset.measurable_sum _ fun j _ => (hupd _).add (hupd _)
      _ ≤ ∫⁻ t, V (a + 1) k (update x' m t) ∂μ m := by
          refine lintegral_mono fun t => ?_
          simp only [hV]
          set c : ℕ → ℝ≥0∞ := fun j => u (k + j) (update x' m t)
          have h2 : ∑ j ∈ Finset.range (a + 1),
              (u (k + j) (update x' m t) + u (k + j + 1) (update x' m t)) =
              ∑ j ∈ Finset.range (a + 1), c j + ∑ j ∈ Finset.range (a + 1), c (j + 1) := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [h2, pow_succ, mul_assoc]
          gcongr
          calc ∑ j ∈ Finset.range (a + 1), c j + ∑ j ∈ Finset.range (a + 1), c (j + 1)
              ≤ ∑ j ∈ Finset.range (a + 1 + 1), c j + ∑ j ∈ Finset.range (a + 1 + 1), c j :=
                add_le_add (by rw [Finset.sum_range_succ c (a + 1)]; exact le_self_add)
                  (by rw [Finset.sum_range_succ' c (a + 1)]; exact le_self_add)
            _ = 2 * ∑ j ∈ Finset.range (a + 1 + 1), c j := (two_mul _).symm
  have hP : ∀ s : Finset (Fin n), ∀ k, u k ≤ ∫⋯∫⁻_s, V s.card k ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro k x'; simp [hV]
    | insert m s hm ih =>
      intro k
      rw [Finset.card_insert_of_notMem hm, lmarginal_insert' _ (hVm _ _) hm]
      calc u k ≤ ∫⋯∫⁻_s, V s.card k ∂μ := ih k
        _ ≤ ∫⋯∫⁻_s, (∫⋯∫⁻_{m}, V (s.card + 1) k ∂μ) ∂μ := lmarginal_mono (step _ _ _)
        _ = _ := by rw [lmarginal_singleton]
  have h := hP Finset.univ k x
  rw [lmarginal_univ, Finset.card_univ, Fintype.card_fin] at h
  rwa [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hu _),
    lintegral_finsetSum _ fun j _ => hu _] at h

/-- The sup bound for a complete target space. -/
private theorem norm_le_sum_integral_norm_iteratedFDeriv_of_completeSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : Vec n → E}
    (hper : IsPeriodic g) (hg : ContDiff ℝ ∞ g) (x : Vec n) :
    ‖g x‖ ≤ 2 ^ n * ∑ j ∈ Finset.range (n + 1), ∫ x', ‖iteratedFDeriv ℝ j g x'‖ ∂torusVolume := by
  set u : ℕ → (Fin n → ℝ) → ℝ≥0∞ :=
    fun i x' => ‖iteratedFDeriv ℝ i g (WithLp.toLp 2 x')‖ₑ with hu_def
  have hcont : ∀ i, Continuous (iteratedFDeriv ℝ i g) := fun i =>
    hg.continuous_iteratedFDeriv (mod_cast le_top)
  have hu : ∀ i, Measurable (u i) := fun i =>
    ((hcont i).comp (PiLp.continuous_toLp 2 _)).enorm.measurable
  have h1 : ∀ i (x' : Fin n → ℝ) (m : Fin n),
      u i x' ≤ ∫⁻ t in Ioo 0 1, (u i (update x' m t) + u (i + 1) (update x' m t)) := by
    intro i x' m
    set c : Vec n := WithLp.toLp 2 (update x' m 0)
    set v : Vec n := EuclideanSpace.single m 1
    have hcv : ∀ t, WithLp.toLp 2 (update x' m t) = c + t • v := by
      intro t
      ext j
      by_cases hj : j = m
      · subst hj; simp [c, v]
      · simp [c, v, hj]
    have hx' : WithLp.toLp 2 x' = c + x' m • v := by rw [← hcv, update_eq_self]
    simp only [hu_def, hcv, hx']
    have hDi : Differentiable ℝ (iteratedFDeriv ℝ i g) :=
      hg.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _)
    have hDc : Continuous (fderiv ℝ (iteratedFDeriv ℝ i g)) :=
      (hg.iteratedFDeriv_right (m := 1) (mod_cast le_top)).continuous_fderiv one_ne_zero
    have hv : v = latticeVec (Pi.single m 1) := by
      ext j
      by_cases hj : j = m
      · subst hj; simp [v, latticeVec]
      · simp [v, latticeVec, hj]
    have hvnorm : ‖v‖ₑ = 1 := by rw [← ofReal_norm]; simp [v]
    refine enorm_le_setLIntegral_Ioo_of_periodic (F := fun t => iteratedFDeriv ℝ i g (c + t • v))
      (F' := fun t => fderiv ℝ (iteratedFDeriv ℝ i g) (c + t • v) v) (fun t => ?_) ?_
      (fun t => ?_) (fun t => ?_) (x' m)
    · have h := HasDerivAt.const_add c (HasDerivAt.smul_const (hasDerivAt_id t) v)
      simp only [id, one_smul] at h
      exact (hDi _).hasFDerivAt.comp_hasDerivAt t h
    · exact (hDc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    · have h := (hper.isPeriodic_iteratedFDeriv i) (Pi.single m 1) (c + t • v)
      rw [← hv] at h
      simp only [add_smul, one_smul, ← add_assoc, h]
    · calc ‖fderiv ℝ (iteratedFDeriv ℝ i g) (c + t • v) v‖ₑ
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ i g) (c + t • v)‖ₑ * ‖v‖ₑ :=
            ContinuousLinearMap.le_opENorm _ _
        _ = ‖iteratedFDeriv ℝ (i + 1) g (c + t • v)‖ₑ := by
            rw [hvnorm, mul_one, ← ofReal_norm, ← ofReal_norm, norm_fderiv_iteratedFDeriv]
  have hB := le_two_pow_mul_sum_lintegral_pi u hu h1 0 (WithLp.ofLp x)
  have hconv : ∀ j, ∫⁻ x', u j x' ∂Measure.pi (fun _ => (volume : Measure ℝ).restrict (Ioo 0 1)) =
      ENNReal.ofReal (∫ x', ‖iteratedFDeriv ℝ j g x'‖ ∂torusVolume) := by
    intro j
    have hint : Integrable (iteratedFDeriv ℝ j g) torusVolume :=
      ((hper.isPeriodic_iteratedFDeriv j).memLp_top (hcont j)).integrable le_top
    have hcube : (WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1) =
        (unitCube : Set (Vec n)) := by
      ext y; simp [unitCube]
    rw [ofReal_integral_norm_eq_lintegral_enorm hint,
      ← Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) fun _ => Ioo 0 1,
      ← volume_pi, ← (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) (hu j), hcube]
  simp only [zero_add, hconv] at hB
  have hI : ∀ j, 0 ≤ ∫ x', ‖iteratedFDeriv ℝ j g x'‖ ∂torusVolume := fun j =>
    integral_nonneg fun _ => norm_nonneg _
  have hlhs : u 0 (WithLp.ofLp x) = ENNReal.ofReal ‖g x‖ := by
    simp only [hu_def, WithLp.toLp_ofLp]
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
  rw [hlhs, ← ENNReal.ofReal_sum_of_nonneg fun j _ => hI j] at hB
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  exact hB

/-- **A sup bound for smooth periodic functions** (infrastructure, no graph node). A smooth
`ℤⁿ`-periodic function `g` on `ℝⁿ`, with values in any normed space, is bounded by the `L¹(𝕋ⁿ)`
norms of its derivatives of order at most `n`: `‖g x‖ ≤ 2ⁿ ∑_{j ≤ n} ∫_{𝕋ⁿ} ‖Dʲ g‖` for every
`x`. -/
theorem IsPeriodic.norm_le_sum_integral_norm_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Vec n → E} (hper : IsPeriodic g) (hg : ContDiff ℝ ∞ g) (x : Vec n) :
    ‖g x‖ ≤ 2 ^ n * ∑ j ∈ Finset.range (n + 1), ∫ x', ‖iteratedFDeriv ℝ j g x'‖ ∂torusVolume := by
  let ι : E →ₗᵢ[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have h := norm_le_sum_integral_norm_iteratedFDeriv_of_completeSpace (g := ι ∘ g)
    (fun z x => congrArg ι (hper z x)) (ι.contDiff.comp hg) x
  have hnorm : ∀ j x', ‖iteratedFDeriv ℝ j (ι ∘ g) x'‖ = ‖iteratedFDeriv ℝ j g x'‖ := fun j x' =>
    ι.norm_iteratedFDeriv_comp_left hg.contDiffAt (mod_cast le_top)
  calc ‖g x‖ = ‖(ι ∘ g) x‖ := (ι.norm_map _).symm
    _ ≤ _ := h
    _ = _ := by simp only [hnorm]

end StationaryKFP
