/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak compactness in `H¹(𝕋ⁿ)`

Graph node `ext:hilbert-weak-compactness` of `main-ndim-projection.tex` (commit `1f1676f`): a
bounded sequence in `H¹(𝕋ⁿ)` has a subsequence that converges weakly in `H¹(𝕋ⁿ)`. The source
uses this without proof in step 1 of `thm:selected-stationary-limit` (l.3959–3964) and in
`thm:limit-corrector-rate` (l.4825–4826). The norm is that of l.648–652,
`‖w‖²_{H¹} = ‖w‖²_{L²} + ‖∇ₓw‖²_{L²}` (`h1Norm`), and `H¹(𝕋ⁿ)` is read as in ruling R3: the
`ℤⁿ`-periodic functions that are square integrable on the cell and have a periodic weak gradient
on `ℝⁿ` (`IsPeriodicH1With`).

## Weak convergence in `H¹(𝕋ⁿ)`, componentwise

`exists_strictMono_isPeriodicH1With_weakLimit` states weak convergence in `H¹(𝕋ⁿ)`
componentwise: `w_j ⇀ w₀` weakly in `L²(𝕋ⁿ)`, `Dw_j ⇀ Dw₀` weakly in `L²(𝕋ⁿ; ℝⁿ)`, and the
limit pair `(w₀, Dw₀)` is again in `H¹(𝕋ⁿ)`. This is weak convergence in `H¹(𝕋ⁿ)`:
* The norm of l.648–652 makes `w ↦ (w, ∇ₓw)` an isometry of `H¹(𝕋ⁿ)` onto a subspace of the
  Hilbert space `L²(𝕋ⁿ) × L²(𝕋ⁿ; ℝⁿ)` (with the product norm `‖(f, F)‖² = ‖f‖² + ‖F‖²`), and
  that subspace is closed, because `H¹(𝕋ⁿ)` is complete; `hasWeakGradient_of_tendsto` shows
  directly that it is even weakly sequentially closed.
* A bounded linear functional on a closed subspace of a Hilbert space extends to the whole space
  with the same norm (compose it with the orthogonal projection), and by the Riesz
  representation theorem the functionals on `L²(𝕋ⁿ) × L²(𝕋ⁿ; ℝⁿ)` are exactly
  `(f, F) ↦ ∫ f g + ∫ F·G` with `g ∈ L²(𝕋ⁿ)` and `G ∈ L²(𝕋ⁿ; ℝⁿ)`. Conversely, every such pair
  `(g, G)` restricts to a bounded functional on `H¹(𝕋ⁿ)`, by Cauchy–Schwarz.
* So `w_j ⇀ w₀` in `H¹(𝕋ⁿ)` means `∫ w_j g + ∫ Dw_j·G → ∫ w₀ g + ∫ Dw₀·G` for all such `g` and
  `G`. Taking `G = 0`, respectively `g = 0`, this is equivalent to the two componentwise
  statements.

## Proof

* `exists_strictMono_tendsto_inner`: the sequential Banach–Alaoglu theorem
  (`WeakDual.isSeqCompact_closedBall`) in a separable Hilbert space, carried through the Riesz
  isometry `InnerProductSpace.toDual`.
* `exists_strictMono_tendsto_integral_mul` and `exists_strictMono_tendsto_integral_inner`: the
  same lemma in the separable Hilbert spaces `L²(𝕋ⁿ)` and `L²(𝕋ⁿ; ℝⁿ)`, written with integrals.
* `hasWeakGradient_of_tendsto`: the weak-gradient identity passes to weak `L²(𝕋ⁿ)` limits.
  Against a compactly supported test function, the integral over `ℝⁿ` of a periodic function
  unfolds into finitely many integrals over the cell (`exists_finset_integral_mul_eq_sum`), each
  of them a pairing with a bounded, hence square integrable, function on `𝕋ⁿ`.
* `exists_strictMono_isPeriodicH1With_weakLimit`: a subsequence along which `w_j` converges
  weakly, a further one along which `Dw_j` does, and the periodic representatives
  (`periodicRep`) of the two limits.
* `ae_eq_of_tendsto_integral_mul`: weak `L²(𝕋ⁿ)` limits are unique. At l.3959–3966 it identifies
  the strong `L²` limit from the compact embedding with the weak `H¹` limit; in the graph this
  identification is the edge "to the same limit" of `ext:rellich-torus`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Sequential weak compactness in a separable Hilbert space -/

/-- **Bounded sequences in a separable Hilbert space have weakly convergent subsequences.** The
limit has norm at most the bound. This is the Hilbert-space core of graph node
`ext:hilbert-weak-compactness` (TeX l.3959–3964 and l.4825–4826). -/
theorem exists_strictMono_tendsto_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (x : ℕ → H)
    {R : ℝ} (hR : ∀ j, ‖x j‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x₀ : H, ‖x₀‖ ≤ R ∧
      ∀ y : H, Tendsto (fun j => ⟪x (φ j), y⟫) atTop (𝓝 ⟪x₀, y⟫) := by
  set T := InnerProductSpace.toDual ℝ H
  have hs : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) :=
    WeakDual.isSeqCompact_closedBall ℝ H 0 R
  have hmem : ∀ j, StrongDual.toWeakDual (T (x j)) ∈
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) := by
    intro j
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖T (x j)‖ ≤ R
    rw [LinearIsometryEquiv.norm_map]
    exact hR j
  obtain ⟨ℓ, hℓ, φ, hφ, hlim⟩ := hs hmem
  refine ⟨φ, hφ, T.symm (WeakDual.toStrongDual ℓ), ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using hℓ
  · intro y
    have h := ((WeakDual.eval_continuous y).tendsto ℓ).comp hlim
    have h1 : ∀ j, ((fun x : WeakDual ℝ H => x y) ∘
        (fun j => StrongDual.toWeakDual (T (x j))) ∘ φ) j = ⟪x (φ j), y⟫ := by
      intro j
      simp [T, InnerProductSpace.toDual_apply_apply]
    have h2 : ℓ y = ⟪T.symm (WeakDual.toStrongDual ℓ), y⟫ := by
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    rw [funext h1, h2] at h
    exact h

/-! ### Weak compactness in `L²(𝕋ⁿ)` -/

/-- **Weak compactness in `L²(𝕋ⁿ)`.** A sequence bounded in `L²(𝕋ⁿ)` has a subsequence that
converges weakly in `L²(𝕋ⁿ)`, to a limit with the same bound. Graph node
`ext:hilbert-weak-compactness` (TeX l.3959–3964 and l.4825–4826), function component. -/
theorem exists_strictMono_tendsto_integral_mul {f : ℕ → Vec n → ℝ}
    (hf : ∀ j, MemLp (f j) 2 torusVolume) {C : ℝ} (hC : ∀ j, (torusL2Norm (f j)).toReal ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f₀ : Vec n → ℝ, MemLp f₀ 2 torusVolume ∧
      (torusL2Norm f₀).toReal ≤ C ∧
      ∀ g : Vec n → ℝ, MemLp g 2 torusVolume →
        Tendsto (fun j => ∫ x, f (φ j) x * g x ∂torusVolume) atTop
          (𝓝 (∫ x, f₀ x * g x ∂torusVolume)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨φ, hφ, x₀, hx₀, hlim⟩ := exists_strictMono_tendsto_inner
    (fun j => (hf j).toLp (f j)) (R := C) (fun j => by
      rw [Lp.norm_toLp]
      exact hC j)
  refine ⟨φ, hφ, x₀, Lp.memLp x₀, ?_, fun g hg => ?_⟩
  · rw [torusL2Norm, ← Lp.norm_def]
    exact hx₀
  · have h := hlim (hg.toLp g)
    simp only [L2.inner_def] at h
    have e1 : ∀ j, ∫ a, ⟪((hf (φ j)).toLp (f (φ j)) : Vec n → ℝ) a, (hg.toLp g : Vec n → ℝ) a⟫
        ∂torusVolume = ∫ x, f (φ j) x * g x ∂torusVolume := by
      intro j
      refine integral_congr_ae ?_
      filter_upwards [(hf (φ j)).coeFn_toLp, hg.coeFn_toLp] with a h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
      simp [mul_comm]
    have e2 : ∫ a, ⟪(x₀ : Vec n → ℝ) a, (hg.toLp g : Vec n → ℝ) a⟫ ∂torusVolume
        = ∫ x, (x₀ : Vec n → ℝ) x * g x ∂torusVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with a h2
      rw [h2, real_inner_eq_re_inner, RCLike.inner_apply]
      simp [mul_comm]
    rw [funext e1, e2] at h
    exact h

/-- **Weak compactness in `L²(𝕋ⁿ; ℝⁿ)`.** A sequence of vector fields bounded in `L²(𝕋ⁿ)` has a
subsequence that converges weakly in `L²(𝕋ⁿ; ℝⁿ)`, to a limit with the same bound. Graph node
`ext:hilbert-weak-compactness` (TeX l.3959–3964 and l.4825–4826), gradient component. -/
theorem exists_strictMono_tendsto_integral_inner {F : ℕ → Vec n → Vec n}
    (hF : ∀ j, MemLp (F j) 2 torusVolume) {C : ℝ} (hC : ∀ j, (torusL2Norm (F j)).toReal ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F₀ : Vec n → Vec n, MemLp F₀ 2 torusVolume ∧
      (torusL2Norm F₀).toReal ≤ C ∧
      ∀ G : Vec n → Vec n, MemLp G 2 torusVolume →
        Tendsto (fun j => ∫ x, ⟪F (φ j) x, G x⟫ ∂torusVolume) atTop
          (𝓝 (∫ x, ⟪F₀ x, G x⟫ ∂torusVolume)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨φ, hφ, x₀, hx₀, hlim⟩ := exists_strictMono_tendsto_inner
    (fun j => (hF j).toLp (F j)) (R := C) (fun j => by
      rw [Lp.norm_toLp]
      exact hC j)
  refine ⟨φ, hφ, x₀, Lp.memLp x₀, ?_, fun G hG => ?_⟩
  · rw [torusL2Norm, ← Lp.norm_def]
    exact hx₀
  · have h := hlim (hG.toLp G)
    simp only [L2.inner_def] at h
    have e1 : ∀ j, ∫ a, ⟪((hF (φ j)).toLp (F (φ j)) : Vec n → Vec n) a,
        (hG.toLp G : Vec n → Vec n) a⟫ ∂torusVolume = ∫ x, ⟪F (φ j) x, G x⟫ ∂torusVolume := by
      intro j
      refine integral_congr_ae ?_
      filter_upwards [(hF (φ j)).coeFn_toLp, hG.coeFn_toLp] with a h1 h2
      rw [h1, h2]
    have e2 : ∫ a, ⟪(x₀ : Vec n → Vec n) a, (hG.toLp G : Vec n → Vec n) a⟫ ∂torusVolume
        = ∫ x, ⟪(x₀ : Vec n → Vec n) x, G x⟫ ∂torusVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with a h2
      rw [h2]
    rw [funext e1, e2] at h
    exact h

/-! ### The weak gradient passes to weak limits -/

/-- A bounded continuous function is square integrable on `𝕋ⁿ`. -/
private theorem memLp_two_of_continuous_bounded {g : Vec n → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : MemLp g 2 torusVolume :=
  MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **The weak-gradient relation is closed under weak `L²(𝕋ⁿ)` limits.** If `(w_j, Dw_j)` are
`H¹(𝕋ⁿ)` pairs, `w_j ⇀ w₀` and `Dw_j ⇀ Dw₀` weakly in `L²(𝕋ⁿ)`, and `w₀`, `Dw₀` are periodic and
square integrable on the cell, then `Dw₀` is the weak gradient of `w₀`. Graph node
`ext:hilbert-weak-compactness` (TeX l.3959–3964 and l.4825–4826): the limit of a weakly
convergent sequence in `H¹(𝕋ⁿ)` lies in `H¹(𝕋ⁿ)`. -/
theorem hasWeakGradient_of_tendsto {w : ℕ → Vec n → ℝ} {Dw : ℕ → Vec n → Vec n}
    (hw : ∀ j, IsPeriodicH1With (w j) (Dw j)) {w₀ : Vec n → ℝ} {Dw₀ : Vec n → Vec n}
    (hper : IsPeriodic w₀) (hDper : IsPeriodic Dw₀) (h₀ : MemLp w₀ 2 torusVolume)
    (hD₀ : MemLp Dw₀ 2 torusVolume)
    (hlim : ∀ g, MemLp g 2 torusVolume → Tendsto (fun j => ∫ x, w j x * g x ∂torusVolume)
      atTop (𝓝 (∫ x, w₀ x * g x ∂torusVolume)))
    (hDlim : ∀ G, MemLp G 2 torusVolume → Tendsto (fun j => ∫ x, ⟪Dw j x, G x⟫ ∂torusVolume)
      atTop (𝓝 (∫ x, ⟪Dw₀ x, G x⟫ ∂torusVolume))) :
    HasWeakGradient w₀ Dw₀ := by
  intro φ hφ hφc
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (∇ φ) :=
    (hφc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _)
  ext i
  -- the `i`-th coordinates of both sides, for any periodic square integrable pair
  have hgi_cont : Continuous fun x => (∇ φ x) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous.comp hgrad_cont
  have hgi_supp : HasCompactSupport fun x => (∇ φ x) i :=
    hgrad_supp.comp_left (g := fun v : Vec n => v i) (by simp)
  obtain ⟨B₁, hB₁⟩ := exists_finset_integral_mul_eq_sum hgi_cont hgi_supp
  obtain ⟨B₂, hB₂⟩ := exists_finset_integral_mul_eq_sum hφ.continuous hφc
  have lhs : ∀ (u : Vec n → ℝ), IsPeriodic u → MemLp u 2 torusVolume →
      (∫ x, u x • ∇ φ x) i = ∑ z ∈ B₁, ∫ x, (∇ φ (x + latticeVec z)) i * u x ∂torusVolume := by
    intro u hu hu2
    have hloc := locallyIntegrable_of_isPeriodic hu (integrableOn_cell_of_memLp hu2)
    have hint : Integrable fun x => u x • ∇ φ x :=
      hloc.integrable_smul_right_of_hasCompactSupport hgrad_cont hgrad_supp
    rw [integral_apply_coord hint]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← hB₁ u hu (integrableOn_cell_of_memLp hu2)]
    simp only [mul_comm]
  have rhs : ∀ (U : Vec n → Vec n), IsPeriodic U → MemLp U 2 torusVolume →
      (-∫ x, φ x • U x) i = -∑ z ∈ B₂, ∫ x, φ (x + latticeVec z) * U x i ∂torusVolume := by
    intro U hU hU2
    have hloc := locallyIntegrable_of_isPeriodic hU (integrableOn_cell_of_memLp hU2)
    have hint : Integrable fun x => φ x • U x :=
      hloc.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hUi_per : IsPeriodic fun x => U x i := fun z x => by simp only [hU z x]
    have hUi_int : IntegrableOn (fun x => U x i) (cell n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp
        (integrableOn_cell_of_memLp hU2)
    rw [PiLp.neg_apply, integral_apply_coord hint]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hB₂ _ hUi_per hUi_int]
  -- pass to the limit in each identity
  have hw0 : ∀ j, IsPeriodic (w j) := fun j => (hw j).1
  have hDw0 : ∀ j, IsPeriodic (Dw j) := fun j => (hw j).2.1
  have hw2 : ∀ j, MemLp (w j) 2 torusVolume := fun j => (hw j).2.2.1
  have hDw2 : ∀ j, MemLp (Dw j) 2 torusVolume := fun j => (hw j).2.2.2.1
  have hweak : ∀ j, HasWeakGradient (w j) (Dw j) := fun j => (hw j).2.2.2.2
  have hseq : ∀ j, ∑ z ∈ B₁, ∫ x, (∇ φ (x + latticeVec z)) i * w j x ∂torusVolume =
      -∑ z ∈ B₂, ∫ x, φ (x + latticeVec z) * Dw j x i ∂torusVolume := by
    intro j
    rw [← lhs (w j) (hw0 j) (hw2 j), ← rhs (Dw j) (hDw0 j) (hDw2 j), hweak j φ hφ hφc]
  have hL : Tendsto (fun j => ∑ z ∈ B₁, ∫ x, (∇ φ (x + latticeVec z)) i * w j x ∂torusVolume)
      atTop (𝓝 (∑ z ∈ B₁, ∫ x, (∇ φ (x + latticeVec z)) i * w₀ x ∂torusVolume)) := by
    refine tendsto_finsetSum _ fun z _ => ?_
    obtain ⟨C, hC⟩ := hgi_cont.bounded_above_of_compact_support hgi_supp
    have hg2 : MemLp (fun x => (∇ φ (x + latticeVec z)) i) 2 torusVolume :=
      memLp_two_of_continuous_bounded (hgi_cont.comp (continuous_id.add continuous_const))
        (fun x => hC _)
    simpa only [mul_comm] using hlim _ hg2
  have hR : Tendsto (fun j => -∑ z ∈ B₂, ∫ x, φ (x + latticeVec z) * Dw j x i ∂torusVolume)
      atTop (𝓝 (-∑ z ∈ B₂, ∫ x, φ (x + latticeVec z) * Dw₀ x i ∂torusVolume)) := by
    refine (tendsto_finsetSum _ fun z _ => ?_).neg
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hG2 : MemLp (fun x => φ (x + latticeVec z) • EuclideanSpace.single i (1 : ℝ))
        2 torusVolume := by
      refine MemLp.of_bound (by fun_prop) (C * ‖EuclideanSpace.single i (1 : ℝ)‖)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    have key := hDlim _ hG2
    have e : ∀ (U : Vec n → Vec n) (x : Vec n),
        ⟪U x, φ (x + latticeVec z) • EuclideanSpace.single i (1 : ℝ)⟫ =
          φ (x + latticeVec z) * U x i := by
      intro U x
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    simpa only [e] using key
  have := tendsto_nhds_unique (hL.congr hseq) hR
  rw [lhs w₀ hper h₀, rhs Dw₀ hDper hD₀]
  exact this

/-! ### Weak compactness in `H¹(𝕋ⁿ)` -/

/-- `‖w‖_{L²} ≤ ‖w‖_{H¹}`. -/
private theorem torusL2Norm_le_h1Norm' (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm w ≤ h1Norm w Dw := by
  rw [h1Norm, one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_self_add

/-- `‖∇ₓw‖_{L²} ≤ ‖w‖_{H¹}`. -/
private theorem torusL2Norm_grad_le_h1Norm' (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm Dw ≤ h1Norm w Dw := by
  rw [h1Norm, one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_add_self

/-- **Weak compactness in `H¹(𝕋ⁿ)`.** A sequence of `H¹(𝕋ⁿ)` pairs `(w_j, Dw_j)` that is bounded
in the norm `h1Norm` of l.648–652 has a subsequence that converges weakly in `H¹(𝕋ⁿ)` to an
`H¹(𝕋ⁿ)` pair `(w₀, Dw₀)`: `w_j ⇀ w₀` weakly in `L²(𝕋ⁿ)` and `Dw_j ⇀ Dw₀` weakly in
`L²(𝕋ⁿ; ℝⁿ)`. The module docstring explains why this componentwise form is weak convergence in
`H¹(𝕋ⁿ)`. Graph node `ext:hilbert-weak-compactness` (TeX l.3959–3964 and l.4825–4826). -/
theorem exists_strictMono_isPeriodicH1With_weakLimit {w : ℕ → Vec n → ℝ}
    {Dw : ℕ → Vec n → Vec n} (hw : ∀ j, IsPeriodicH1With (w j) (Dw j)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hb : ∀ j, h1Norm (w j) (Dw j) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w₀ : Vec n → ℝ, ∃ Dw₀ : Vec n → Vec n,
      IsPeriodicH1With w₀ Dw₀ ∧
      (∀ g, MemLp g 2 torusVolume → Tendsto (fun j => ∫ x, w (φ j) x * g x ∂torusVolume)
        atTop (𝓝 (∫ x, w₀ x * g x ∂torusVolume))) ∧
      (∀ G, MemLp G 2 torusVolume → Tendsto (fun j => ∫ x, ⟪Dw (φ j) x, G x⟫ ∂torusVolume)
        atTop (𝓝 (∫ x, ⟪Dw₀ x, G x⟫ ∂torusVolume))) := by
  have hw2 : ∀ j, MemLp (w j) 2 torusVolume := fun j => (hw j).2.2.1
  have hDw2 : ∀ j, MemLp (Dw j) 2 torusVolume := fun j => (hw j).2.2.2.1
  have hb1 : ∀ j, (torusL2Norm (w j)).toReal ≤ C.toReal := fun j =>
    ENNReal.toReal_mono hC ((torusL2Norm_le_h1Norm' _ _).trans (hb j))
  have hb2 : ∀ j, (torusL2Norm (Dw j)).toReal ≤ C.toReal := fun j =>
    ENNReal.toReal_mono hC ((torusL2Norm_grad_le_h1Norm' _ _).trans (hb j))
  obtain ⟨φ₁, hφ₁, f₀, hf₀, -, hlim₁⟩ := exists_strictMono_tendsto_integral_mul hw2 hb1
  obtain ⟨φ₂, hφ₂, F₀, hF₀, -, hlim₂⟩ :=
    exists_strictMono_tendsto_integral_inner (fun j => hDw2 (φ₁ j)) (fun j => hb2 (φ₁ j))
  set w₀ := periodicRep f₀ hf₀.aestronglyMeasurable
  set Dw₀ := periodicRep F₀ hF₀.aestronglyMeasurable
  have ew : w₀ =ᵐ[torusVolume] f₀ := periodicRep_ae_eq _ _
  have eD : Dw₀ =ᵐ[torusVolume] F₀ := periodicRep_ae_eq _ _
  have hw₀ : MemLp w₀ 2 torusVolume := hf₀.ae_eq ew.symm
  have hDw₀ : MemLp Dw₀ 2 torusVolume := hF₀.ae_eq eD.symm
  have L1 : ∀ g, MemLp g 2 torusVolume → Tendsto
      (fun j => ∫ x, w (φ₁ (φ₂ j)) x * g x ∂torusVolume) atTop
      (𝓝 (∫ x, w₀ x * g x ∂torusVolume)) := by
    intro g hg
    have h := (hlim₁ g hg).comp hφ₂.tendsto_atTop
    have e : ∫ x, w₀ x * g x ∂torusVolume = ∫ x, f₀ x * g x ∂torusVolume :=
      integral_congr_ae (by filter_upwards [ew] with x hx; rw [hx])
    rw [e]
    exact h
  have L2 : ∀ G, MemLp G 2 torusVolume → Tendsto
      (fun j => ∫ x, ⟪Dw (φ₁ (φ₂ j)) x, G x⟫ ∂torusVolume) atTop
      (𝓝 (∫ x, ⟪Dw₀ x, G x⟫ ∂torusVolume)) := by
    intro G hG
    have e : ∫ x, ⟪Dw₀ x, G x⟫ ∂torusVolume = ∫ x, ⟪F₀ x, G x⟫ ∂torusVolume :=
      integral_congr_ae (by filter_upwards [eD] with x hx; rw [hx])
    rw [e]
    exact hlim₂ G hG
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, w₀, Dw₀,
    ⟨isPeriodic_periodicRep _ _, isPeriodic_periodicRep _ _, hw₀, hDw₀, ?_⟩, L1, L2⟩
  exact hasWeakGradient_of_tendsto (fun j => hw (φ₁ (φ₂ j))) (isPeriodic_periodicRep _ _)
    (isPeriodic_periodicRep _ _) hw₀ hDw₀ L1 L2

/-! ### Uniqueness of weak limits -/

/-- **Weak `L²(𝕋ⁿ)` limits are unique.** If the pairings of `f_j` with `f₀ − f₁` converge both to
the pairing of `f₀` and to that of `f₁`, then `f₀ = f₁` almost everywhere on `𝕋ⁿ`. Use-site
glue at TeX l.3959–3966: the strong `L²` limit from the compact embedding is the weak `H¹` limit
`u₀`. In the graph this identification is the edge "to the same limit" of `ext:rellich-torus`;
the lemma itself uses only weak limits, as in `ext:hilbert-weak-compactness`. -/
theorem ae_eq_of_tendsto_integral_mul {f : ℕ → Vec n → ℝ} {f₀ f₁ : Vec n → ℝ}
    (h₀ : MemLp f₀ 2 torusVolume) (h₁ : MemLp f₁ 2 torusVolume)
    (hl₀ : Tendsto (fun j => ∫ x, f j x * (f₀ x - f₁ x) ∂torusVolume) atTop
      (𝓝 (∫ x, f₀ x * (f₀ x - f₁ x) ∂torusVolume)))
    (hl₁ : Tendsto (fun j => ∫ x, f j x * (f₀ x - f₁ x) ∂torusVolume) atTop
      (𝓝 (∫ x, f₁ x * (f₀ x - f₁ x) ∂torusVolume))) :
    f₀ =ᵐ[torusVolume] f₁ := by
  have heq := tendsto_nhds_unique hl₀ hl₁
  have hd : MemLp (fun x => f₀ x - f₁ x) 2 torusVolume := h₀.sub h₁
  have hi0 : Integrable (fun x => f₀ x * (f₀ x - f₁ x)) torusVolume := h₀.integrable_mul hd
  have hi1 : Integrable (fun x => f₁ x * (f₀ x - f₁ x)) torusVolume := h₁.integrable_mul hd
  have hsq : ∫ x, (f₀ x - f₁ x) ^ 2 ∂torusVolume = 0 := by
    have : ∫ x, (f₀ x - f₁ x) ^ 2 ∂torusVolume =
        ∫ x, f₀ x * (f₀ x - f₁ x) ∂torusVolume - ∫ x, f₁ x * (f₀ x - f₁ x) ∂torusVolume := by
      rw [← integral_sub hi0 hi1]
      congr 1
      ext x
      ring
    rw [this, heq, sub_self]
  have hnn : 0 ≤ᵐ[torusVolume] fun x => (f₀ x - f₁ x) ^ 2 :=
    Eventually.of_forall fun x => sq_nonneg _
  have hint : Integrable (fun x => (f₀ x - f₁ x) ^ 2) torusVolume := by
    refine (hd.integrable_mul hd).congr (Eventually.of_forall fun x => ?_)
    simp [pow_two]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hsq
  filter_upwards [hz] with x hx
  have hx' : (f₀ x - f₁ x) ^ 2 = 0 := hx
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx')

end StationaryKFP
