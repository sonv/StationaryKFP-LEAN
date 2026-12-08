/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The Sobolev embedding on `𝕋ⁿ`

The Sobolev exponent `μ` of `eq:mu-def` (`μ = n/(n−2)` for `n ≥ 3` and `μ = 2` for `n = 2`), the
inequality `μ > 1`, and the Sobolev embedding `eq:sobolev-chi`,
`‖f‖²_{L^{2μ}(𝕋ⁿ)} ≤ C_n (‖∇f‖²_{L²(𝕋ⁿ)} + ‖f‖²_{L²(𝕋ⁿ)})` for every `C¹` periodic `f`, with
`C_n` depending only on `n ≥ 2`. This is the graph node `ext:sobolev-embedding-torus`, l.1682–1700
of `main-ndim-projection.tex` (commit `1f1676f`), which the source uses without proof; every use
site applies it to a smooth periodic function. The `H¹` form, `exists_eLpNorm_sq_le_sobolev_h1`,
is in `StationaryKFP.Torus.SobolevEmbeddingH1`.

The proof moves to `ℝⁿ` and applies the Gagliardo–Nirenberg–Sobolev inequality of Mathlib,
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, with `p = 2` and `p' = 2n/(n−2)` for `n ≥ 3`, and
with `p = 4/3` and `p' = 4` for `n = 2`; in both cases `p' = 2μ` and `1/p' = 1/p − 1/n`.
* A cutoff `χ`, a `ContDiffBump` equal to `1` on the ball of radius `n + 1` (which contains the
  cell) and supported in the closed ball `B` of radius `n + 2`, makes `χ f` compactly supported
  and `C¹`, and `χ f = f` on the cube.
* By the product rule, `‖D(χ f)‖ ≤ L (‖∇f‖ + |f|)` on `B` and `D(χ f) = 0` off `B`, where
  `L = max 1 M` and `M` bounds `‖Dχ‖`.
* Hölder's inequality on `B` bounds the `L^p(B)` norm by `|B|^{1/p − 1/2}` times the `L²(B)` norm.
* `B` is covered by the translates of the cell `[0,1)ⁿ` by the `N = (4n + 5)ⁿ` lattice vectors of
  a box, so `‖F‖_{L²(B)} ≤ N^{1/2} ‖F‖_{L²(𝕋ⁿ)}` for periodic `F`.

So `‖f‖_{L^{2μ}(𝕋ⁿ)} ≤ K (‖∇f‖_{L²(𝕋ⁿ)} + ‖f‖_{L²(𝕋ⁿ)})` with
`K = C_GNS |B|^{1/p − 1/2} L N^{1/2}`, where `C_GNS = SNormLESNormFDerivOfEqConst ℝ volume p` is
the constant of Mathlib's inequality (and `|B|^{1/p − 1/2} = 1` for `n ≥ 3`). The theorem holds
with `C_n = 2 K²`.

`sobolevExponent` is a definition whose value its consumers may need, so the section is
`@[expose]`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Gradient Pointwise

namespace StationaryKFP

variable {n : ℕ}

/-- **The Sobolev exponent `μ` of `eq:mu-def`** (l.1682–1688): `μ = n/(n−2)` for `n ≥ 3` and
`μ = 2` for `n = 2`. The source defines `μ` only for `n ≥ 2`; every statement about it assumes
`2 ≤ n`. -/
noncomputable def sobolevExponent (n : ℕ) : ℝ :=
  if n = 2 then 2 else (n : ℝ) / ((n : ℝ) - 2)

/-- **`μ > 1`** (l.1689: "so that in either case `μ > 1`"). -/
theorem one_lt_sobolevExponent (hn : 2 ≤ n) : 1 < sobolevExponent n := by
  unfold sobolevExponent
  split_ifs with h
  · norm_num
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    rw [one_lt_div (by linarith)]
    linarith

/-! ### Folding integrals over a ball onto the cell -/

/-- **Folding onto the cell.** For a periodic `F ≥ 0`, `∫⁻_{B(0,R)} F ≤ N ∫⁻_{[0,1)ⁿ} F`, where
`N` is the number of lattice vectors in the box of half-width `⌈n + R⌉`: the ball is covered by
the translates of the cell by these vectors. -/
private theorem lintegral_closedBall_le_card_mul (R : ℝ) {F : Vec n → ℝ≥0∞}
    (hF : IsPeriodic F) :
    ∫⁻ x in Metric.closedBall (0 : Vec n) R, F x ≤
      (box (n := n) ⌈(n : ℝ) + R⌉₊).card * ∫⁻ x in cell n, F x := by
  have := countable_lattice (n := n)
  set S := box (n := n) ⌈(n : ℝ) + R⌉₊
  have hsub : Metric.closedBall (0 : Vec n) R ⊆
      ⋃ z ∈ S, (latticeEquiv z +ᵥ cell n : Set (Vec n)) := by
    intro y hy
    have hcell := sub_latticeVec_floor_mem_cell y
    refine Set.mem_iUnion₂.2 ⟨fun i => ⌊y i⌋, ?_, ?_⟩
    · refine mem_box_of_norm_le (x := y - latticeVec fun i => ⌊y i⌋)
        (norm_le_of_mem_cell hcell) ?_
      simpa [mem_closedBall_zero_iff] using hy
    · rw [Set.mem_vadd_set_iff_neg_vadd_mem, AddSubgroup.vadd_def, vadd_eq_add]
      convert hcell using 1
      simp [coe_latticeEquiv, neg_add_eq_sub]
  calc ∫⁻ x in Metric.closedBall (0 : Vec n) R, F x
      ≤ ∫⁻ x in ⋃ z ∈ S, (latticeEquiv z +ᵥ cell n : Set (Vec n)), F x :=
        lintegral_mono_set hsub
    _ ≤ ∫⁻ x, F x ∂(Measure.sum fun z : (S : Set (Fin n → ℤ)) =>
          volume.restrict (latticeEquiv (z : Fin n → ℤ) +ᵥ cell n)) :=
        lintegral_mono' (Measure.restrict_biUnion_le Finite.to_countable) le_rfl
    _ = ∑' z : (S : Set (Fin n → ℤ)), ∫⁻ x in latticeEquiv (z : Fin n → ℤ) +ᵥ cell n, F x :=
        lintegral_sum_measure _ _
    _ = ∑ z ∈ S, ∫⁻ x in latticeEquiv z +ᵥ cell n, F x :=
        Finset.tsum_subtype' S fun z => ∫⁻ x in latticeEquiv z +ᵥ cell n, F x
    _ = ∑ z ∈ S, ∫⁻ x in cell n, F x :=
        Finset.sum_congr rfl fun z _ =>
          (isAddFundamentalDomain_cell.vadd _).setLIntegral_eq isAddFundamentalDomain_cell F
            (isPeriodic_vadd hF)
    _ = S.card * ∫⁻ x in cell n, F x := by rw [Finset.sum_const, nsmul_eq_mul]

/-- For a continuous periodic `F`, `‖F‖_{L²(B(0,R))} ≤ N^{1/2} ‖F‖_{L²(𝕋ⁿ)}`, with `N` as in
`lintegral_closedBall_le_card_mul`. -/
private theorem eLpNorm_restrict_closedBall_le {E : Type*} [NormedAddCommGroup E] (R : ℝ)
    {F : Vec n → E} (hF : IsPeriodic F) (hFc : Continuous F) :
    eLpNorm F 2 (volume.restrict (Metric.closedBall (0 : Vec n) R)) ≤
      ((box (n := n) ⌈(n : ℝ) + R⌉₊).card : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm F 2 torusVolume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hFc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hFc.aestronglyMeasurable, torusVolume_eq_restrict_cell, ENNReal.toReal_ofNat,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  exact lintegral_closedBall_le_card_mul R fun z x => by simp only [hF z x]

/-! ### The exponents -/

/-- The exponents of the Gagliardo–Nirenberg–Sobolev inequality: `p = 2` for `n ≥ 3` and
`p = 4/3` for `n = 2`. Then `1 ≤ p ≤ 2` and `1/(2μ) = 1/p − 1/n`. -/
private theorem exists_gns_exponent (hn : 2 ≤ n) :
    ∃ p : ℝ≥0, 1 ≤ p ∧ p ≤ 2 ∧
      (((2 * sobolevExponent n).toNNReal : ℝ≥0) : ℝ)⁻¹ = ((p⁻¹ : ℝ≥0) : ℝ) - (n : ℝ)⁻¹ := by
  rcases eq_or_ne n 2 with rfl | h2
  · refine ⟨4 / 3, ?_, ?_, ?_⟩
    · rw [one_le_div (by norm_num)]
      norm_num
    · rw [div_le_iff₀ (by norm_num)]
      norm_num
    · simp only [sobolevExponent, ↓reduceIte]
      norm_num
  · refine ⟨2, one_le_two, le_rfl, ?_⟩
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have h0 : (0 : ℝ) < n - 2 := by linarith
    simp only [sobolevExponent, h2, ↓reduceIte]
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    field_simp

/-! ### The embedding -/

/-- The Sobolev embedding before squaring:
`‖f‖_{L^{2μ}(𝕋ⁿ)} ≤ K (‖∇f‖_{L²(𝕋ⁿ)} + ‖f‖_{L²(𝕋ⁿ)})` for `C¹` periodic `f`, with a finite `K`
depending only on `n`. -/
private theorem exists_eLpNorm_le_sobolev (hn : 2 ≤ n) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ f : Vec n → ℝ, ContDiff ℝ 1 f → IsPeriodic f →
      eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ≤
        K * (torusL2Norm (∇ f) + torusL2Norm f) := by
  obtain ⟨p, hp1, hp2, hp'⟩ := exists_gns_exponent hn
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump (0 : Vec n), χ.rIn = n + 1 ∧ χ.rOut = n + 2 :=
    ⟨⟨n + 1, n + 2, by positivity, by linarith⟩, rfl, rfl⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  set R : ℝ := n + 2
  set B : Set (Vec n) := Metric.closedBall 0 R
  set L : ℝ := max 1 M
  set S := box (n := n) ⌈(n : ℝ) + R⌉₊
  set C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Vec n)) p
  set V : ℝ≥0∞ := volume B ^ (1 / (p : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  set s : ℝ≥0∞ := (S.card : ℝ≥0∞) ^ (1 / 2 : ℝ)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp1)
  have hV : V ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ measure_closedBall_lt_top.ne
    rw [ENNReal.coe_toReal, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le hp0 (by exact_mod_cast hp2)
  have hs : s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)
  refine ⟨C₀ * V * ‖L‖ₑ * s, by finiteness, fun f hf hper => ?_⟩
  set g : Vec n → ℝ := fun x => χ x * f x
  have hg : ContDiff ℝ 1 g := hχ1.mul hf
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  -- `χ f = f` on the cube, where `χ = 1`
  have hfg : ∀ x ∈ unitCube, f x = g x := by
    intro x hx
    have hxc : x ∈ cell n := mem_cell.2 fun i => ⟨(hx i).1.le, (hx i).2⟩
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      rw [hχin]; linarith [norm_le_of_mem_cell hxc]))
    show f x = χ x * f x
    rw [h1, one_mul]
  -- the pointwise bound on the derivative of `χ f`
  have hpt : ∀ x, ‖fderiv ℝ g x‖ ≤ B.indicator (fun y => L * (‖∇ f y‖ + ‖f y‖)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hd : fderiv ℝ g x = χ x • fderiv ℝ f x + f x • fderiv ℝ χ x :=
        fderiv_fun_mul (hχ1.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)
      have hχx : ‖χ x‖ ≤ 1 := by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
      have hgrad : ‖∇ f x‖ = ‖fderiv ℝ f x‖ :=
        (InnerProductSpace.toDual ℝ (Vec n)).symm.norm_map _
      have h1 : ‖χ x • fderiv ℝ f x‖ ≤ L * ‖∇ f x‖ := by
        rw [norm_smul, hgrad]
        calc ‖χ x‖ * ‖fderiv ℝ f x‖ ≤ 1 * ‖fderiv ℝ f x‖ :=
              mul_le_mul_of_nonneg_right hχx (norm_nonneg _)
          _ ≤ L * ‖fderiv ℝ f x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have h2 : ‖f x • fderiv ℝ χ x‖ ≤ L * ‖f x‖ := by
        rw [norm_smul, mul_comm L]
        exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_right _ _)) (norm_nonneg _)
      rw [hd, mul_add]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · rw [Set.indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ, norm_zero]
      intro hxg
      apply hx
      have hsub : tsupport g ⊆ tsupport χ := tsupport_mul_subset_left
      have hxχ := hsub hxg
      rwa [χ.tsupport_eq, hχout] at hxχ
  set h : Vec n → ℝ := fun y => L * (‖∇ f y‖ + ‖f y‖)
  have hhc : Continuous h :=
    continuous_const.mul ((continuous_gradient hf).norm.add hf.continuous.norm)
  have h1 : eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ≤
      eLpNorm g (ENNReal.ofReal (2 * sobolevExponent n)) volume :=
    (eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_unitCube hfg)).trans_le
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  -- the Gagliardo–Nirenberg–Sobolev inequality on `ℝⁿ`
  have h2 : eLpNorm g (ENNReal.ofReal (2 * sobolevExponent n)) volume ≤
      C₀ * eLpNorm (fderiv ℝ g) p volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq volume hg hgc hp1
      (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; exact hp')
  have h3 : eLpNorm (fderiv ℝ g) p volume ≤ eLpNorm h p (volume.restrict B) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
    exact eLpNorm_mono_real (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable hpt
  -- Hölder on the ball, `p ≤ 2`
  have h4 : eLpNorm h p (volume.restrict B) ≤ eLpNorm h 2 (volume.restrict B) * V := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
      (show (p : ℝ≥0∞) ≤ 2 by exact_mod_cast hp2) hhc.aestronglyMeasurable
    rwa [Measure.restrict_apply_univ] at this
  have h5 : eLpNorm h 2 (volume.restrict B) ≤
      ‖L‖ₑ * (eLpNorm (∇ f) 2 (volume.restrict B) + eLpNorm f 2 (volume.restrict B)) := by
    have hh : h = L • ((fun y => ‖∇ f y‖) + fun y => ‖f y‖) := rfl
    rw [hh, eLpNorm_const_smul]
    gcongr
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_norm _ (continuous_gradient hf).aestronglyMeasurable,
      eLpNorm_norm _ hf.continuous.aestronglyMeasurable]
  -- folding the ball onto the cell
  have h6 : eLpNorm (∇ f) 2 (volume.restrict B) ≤ s * torusL2Norm (∇ f) :=
    eLpNorm_restrict_closedBall_le R (isPeriodic_gradient hper) (continuous_gradient hf)
  have h7 : eLpNorm f 2 (volume.restrict B) ≤ s * torusL2Norm f :=
    eLpNorm_restrict_closedBall_le R hper hf.continuous
  calc eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume
      ≤ C₀ * (‖L‖ₑ * (s * torusL2Norm (∇ f) + s * torusL2Norm f) * V) := by
        refine h1.trans (h2.trans ?_)
        gcongr
        refine h3.trans (h4.trans ?_)
        gcongr
        exact h5.trans (by gcongr)
    _ = C₀ * V * ‖L‖ₑ * s * (torusL2Norm (∇ f) + torusL2Norm f) := by ring

/-- **The Sobolev embedding `eq:sobolev-chi`** (l.1689–1700): with `μ` of `eq:mu-def`,
`‖f‖²_{L^{2μ}(𝕋ⁿ)} ≤ C_n (‖∇f‖²_{L²(𝕋ⁿ)} + ‖f‖²_{L²(𝕋ⁿ)})`, with `C_n` depending only on `n`,
for every `C¹` periodic `f` (graph node `ext:sobolev-embedding-torus`). -/
theorem exists_eLpNorm_sq_le_sobolev (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, ∀ f : Vec n → ℝ, ContDiff ℝ 1 f → IsPeriodic f →
      eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ^ 2 ≤
        C * (torusL2Norm (∇ f) ^ 2 + torusL2Norm f ^ 2) := by
  obtain ⟨K, hK, hKf⟩ := exists_eLpNorm_le_sobolev hn
  have hK2 : 2 * K ^ 2 ≠ ∞ := by finiteness
  refine ⟨(2 * K ^ 2).toNNReal, fun f hf hper => ?_⟩
  rw [ENNReal.coe_toNNReal hK2]
  set a := torusL2Norm (∇ f)
  set b := torusL2Norm f
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
    norm_num [ENNReal.rpow_two] at h
    exact h
  calc eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ^ 2
      ≤ (K * (a + b)) ^ 2 := by gcongr; exact hKf f hf hper
    _ = K ^ 2 * (a + b) ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * (2 * (a ^ 2 + b ^ 2)) := by gcongr
    _ = 2 * K ^ 2 * (a ^ 2 + b ^ 2) := by ring

end StationaryKFP
