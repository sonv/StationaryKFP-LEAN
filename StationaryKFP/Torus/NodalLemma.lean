/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Lattice

/-!
# The nodal lemma

A lemma of the Kato–Hopf route: the proof, approved by ruling R6, that every normalized smooth
solution of `eq:stationary-approx` is positive.

For a `C¹` periodic function `u` on `𝕋ⁿ`, if Kato's integrals
`∫_{𝕋ⁿ} δ |∇u|² / (u² + δ²)^{3/2}` are bounded by one constant for every `δ > 0`, then every zero
of `u` is a critical point (`gradient_eq_zero_of_integral_kato_le`). This is a statement of real
analysis; it mentions no equation. Together with Kato's bound (`Macroscopic/KatoBound`) and the
Hopf lemma (`Calculus/HopfLemma`) it replaces, in the Kato–Hopf route, the strong maximum principle
and the Krein–Rutman theorem that `main-ndim-projection.tex` (commit `1f1676f`) cites at
l.232–237 for the positivity of the normalized solution of `eq:stationary-approx`.

The argument, by contradiction; the divergence theorem on a box replaces an argument by line
integrals and Fubini's theorem. Suppose `u(x₀) = 0` and `a = ∂ⱼu(x₀) > 0` (replace `u` by `−u`
if the partial derivative is negative). Write `Φ_δ'(s) = s/√(s² + δ²)`, whose derivative is
`δ²/(s² + δ²)^{3/2}`. In the coordinates `Fin n → ℝ`, with the sup norm, there is a box `Q`
around `x₀`, of half-width `r < 1/4` in direction `j`, on which `∂ⱼu ≥ a/2`, and on whose two
faces orthogonal to `eⱼ` one has `u ≥ μ` and `u ≤ −μ` for some `μ > 0` (the mean value theorem
along `eⱼ`, and continuity of `u` at `x₀`). For `δ ≤ μ`, the divergence theorem on `Q` applied to
the field `Φ_δ'(u) eⱼ` gives `∫_Q δ² ∂ⱼu/(u² + δ²)^{3/2} ≥ |face|`, since `Φ_δ'(u) ≥ 1/2` on one
face and `≤ −1/2` on the other. With `(∂ⱼu)² ≥ (a/2) ∂ⱼu` on `Q`, the integral of
`δ² |∇u|²/(u² + δ²)^{3/2}` over `Q` is at least a constant `c₀ > 0` independent of `δ`. The box
lies in a translate of the cell `[0,1)ⁿ`, a fundamental domain of `ℤⁿ`, so this integral is at
most the integral over `𝕋ⁿ`, which is `δ` times Kato's integral, hence at most `δ C`. So
`c₀ ≤ δ C` for all small `δ > 0`, which is absurd.
-/

public section

open MeasureTheory Set
open scoped ContDiff Gradient Pointwise

namespace StationaryKFP

variable {n : ℕ}

/-! ### One-variable facts about `Φ_δ'(s) = s/√(s² + δ²)` -/

/-- The derivative of `Φ_δ'(s) = s/√(s² + δ²)` is `δ²/(s² + δ²)^{3/2}`. -/
private theorem hasDerivAt_div_sqrt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (fun t => t / Real.sqrt (t ^ 2 + δ ^ 2))
      (δ ^ 2 / Real.sqrt (s ^ 2 + δ ^ 2) ^ 3) s := by
  have hq : 0 < s ^ 2 + δ ^ 2 := by positivity
  have h1 : HasDerivAt (fun t => t ^ 2 + δ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (δ ^ 2)
  have hS : 0 < Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_pos.2 hq
  convert (hasDerivAt_id' s).fun_div (h1.sqrt hq.ne') hS.ne' using 1
  have hsq : Real.sqrt (s ^ 2 + δ ^ 2) ^ 2 = s ^ 2 + δ ^ 2 := Real.sq_sqrt hq.le
  field_simp
  rw [hsq]
  ring

/-- `Φ_δ'(s) ≥ 1/2` for `s ≥ δ > 0`. -/
private theorem half_le_div_sqrt {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) :
    1 / 2 ≤ s / Real.sqrt (s ^ 2 + δ ^ 2) := by
  have hs0 : 0 < s := hδ.trans_le hs
  have hS : 0 < Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (s ^ 2 + δ ^ 2) ≤ 2 * s :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [le_div_iff₀ hS]
  linarith

/-- `Φ_δ'(s) ≤ −1/2` for `s ≤ −δ < 0`. -/
private theorem div_sqrt_le_neg_half {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ -δ) :
    s / Real.sqrt (s ^ 2 + δ ^ 2) ≤ -(1 / 2) := by
  have h := half_le_div_sqrt hδ (le_neg_of_le_neg hs)
  rw [neg_sq, neg_div] at h
  linarith

/-! ### Growth along a coordinate line -/

/-- If `∂ⱼf ≥ c` along the segment `τ ∈ [s, t]` of the `j`-th coordinate line through `x`, then
`f` grows by at least `c (t − s)` along it. -/
private theorem mul_sub_le_sub_insertNth {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (j : Fin (m + 1)) (x : Fin m → ℝ) {c s t : ℝ} (hst : s ≤ t)
    (hD : ∀ τ ∈ Icc s t, c ≤ fderiv ℝ f (Fin.insertNth j τ x) (Pi.single j 1)) :
    c * (t - s) ≤ f (Fin.insertNth j t x) - f (Fin.insertNth j s x) := by
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (Fin.insertNth j τ x : Fin (m + 1) → ℝ))
      (Pi.single j 1) τ := by
    intro τ
    rw [hasDerivAt_pi]
    intro k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · simpa using hasDerivAt_id' τ
    · simpa [Fin.succAbove_ne j i] using hasDerivAt_const τ (x i)
  have hφ : ∀ τ : ℝ, HasDerivAt (fun τ => f (Fin.insertNth j τ x))
      (fderiv ℝ f (Fin.insertNth j τ x) (Pi.single j 1)) τ := fun τ =>
    (hf _).hasFDerivAt.comp_hasDerivAt τ (hline τ)
  refine (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (fun τ _ => (hφ τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hφ τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_)
    s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  rw [(hφ τ).deriv]
  exact hD τ (interior_subset hτ)

/-! ### From a box to `𝕋ⁿ` -/

/-- A continuous function is integrable on `𝕋ⁿ`: the unit cube lies in the compact `[0,1]ⁿ`. -/
private theorem integrable_torus_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume := by
  have hK : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine (hg.continuousOn.integrableOn_compact hK).mono_set fun x hx => ?_
  exact ⟨WithLp.ofLp x, mem_univ_pi.2 fun i => Ioo_subset_Icc_self (hx i), WithLp.toLp_ofLp _ _⟩

/-- The integral of a continuous nonnegative periodic function over a box of `Fin n → ℝ` that
lies in the translate `c − (1/2, …, 1/2) + [0,1)ⁿ` of the cell is at most its integral over
`𝕋ⁿ`. -/
private theorem setIntegral_Icc_le_integral_torus {g : Vec n → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hper : IsPeriodic g) {c lo hi : Fin n → ℝ}
    (hlo : ∀ i, c i - 1 / 2 ≤ lo i) (hhi : ∀ i, hi i < c i + 1 / 2) :
    ∫ y in Icc lo hi, g (WithLp.toLp 2 y) ≤ ∫ x, g x ∂torusVolume := by
  have := countable_lattice (n := n)
  set v : Vec n := WithLp.toLp 2 fun i => c i - 1 / 2 with hv
  have hfd : IsAddFundamentalDomain (lattice n) (v +ᵥ cell n) volume :=
    isAddFundamentalDomain_cell.vadd_of_comm v
  have hgv := isPeriodic_vadd hper
  have hint : IntegrableOn g (v +ᵥ cell n) :=
    (isAddFundamentalDomain_cell.integrableOn_iff hfd hgv).1
      (integrableOn_cell_iff.2 (integrable_torus_of_continuous hg))
  have hsub : WithLp.ofLp ⁻¹' Icc lo hi ⊆ v +ᵥ cell n := by
    intro y hy
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_cell]
    intro i
    have h1 := hy.1 i
    have h2 := hy.2 i
    simp only [hv, PiLp.add_apply, PiLp.neg_apply, mem_Ico]
    constructor <;> linarith [hlo i, hhi i]
  calc ∫ y in Icc lo hi, g (WithLp.toLp 2 y)
      = ∫ x in WithLp.ofLp ⁻¹' Icc lo hi, g x :=
        (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
          (MeasurableEquiv.toLp 2 _).measurableEmbedding g (WithLp.ofLp ⁻¹' Icc lo hi)
    _ ≤ ∫ x in v +ᵥ cell n, g x :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => hg0 x)
          hsub.eventuallyLE
    _ = ∫ x in cell n, g x := hfd.setIntegral_eq isAddFundamentalDomain_cell hgv
    _ = ∫ x, g x ∂torusVolume := by rw [torusVolume_eq_restrict_cell]

/-! ### The box estimate -/

/-- **The nodal box estimate.** Let `f` be `C¹` on `Fin (m + 1) → ℝ` (with the sup norm), with
`f y₀ = 0` and `∂ⱼf(y₀) > 0`. There are a box `[lo, hi]` inside the translate
`y₀ − (1/2, …, 1/2) + [0,1)ⁿ` of the cell and constants `c₀, μ > 0` such that
`∫_{[lo,hi]} δ² (∂ⱼf)²/(f² + δ²)^{3/2} ≥ c₀` for every `δ ∈ (0, μ]`. -/
private theorem exists_box_le_integral {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {y₀ : Fin (m + 1) → ℝ} (hy₀ : f y₀ = 0) {j : Fin (m + 1)}
    (ha : 0 < fderiv ℝ f y₀ (Pi.single j 1)) :
    ∃ lo hi : Fin (m + 1) → ℝ, (∀ i, y₀ i - 1 / 2 ≤ lo i) ∧ (∀ i, hi i < y₀ i + 1 / 2) ∧
      ∃ c₀ > 0, ∃ μ > 0, ∀ δ, 0 < δ → δ ≤ μ →
        c₀ ≤ ∫ y in Icc lo hi,
          δ ^ 2 * fderiv ℝ f y (Pi.single j 1) ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 := by
  set e : Fin (m + 1) → ℝ := Pi.single j 1 with he
  set a := fderiv ℝ f y₀ e
  set D : (Fin (m + 1) → ℝ) → ℝ := fun y => fderiv ℝ f y e
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hDc : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- Distances in the sup norm, coordinate by coordinate.
  have hball : ∀ (τ : ℝ) (x : Fin m → ℝ) (ρ : ℝ), |τ - y₀ j| ≤ ρ →
      (∀ i, |x i - y₀ (j.succAbove i)| ≤ ρ) → dist (Fin.insertNth j τ x) y₀ ≤ ρ := by
    intro τ x ρ hτ hx
    rw [dist_pi_le_iff ((abs_nonneg _).trans hτ), Fin.forall_iff_succAbove j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.dist_eq]
    exact ⟨hτ, hx⟩
  -- Step 1: `∂ⱼf ≥ a/2` on the closed ball of radius `r` around `y₀`.
  obtain ⟨ρ, hρ, hρD⟩ := Metric.continuousAt_iff.1 hDc.continuousAt (a / 2) (half_pos ha)
  set r := min (ρ / 2) (1 / 8)
  have hr : 0 < r := lt_min (half_pos hρ) (by norm_num)
  have hr8 : r ≤ 1 / 8 := min_le_right _ _
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hrD : ∀ y, dist y y₀ ≤ r → a / 2 ≤ D y := by
    intro y hy
    have h := hρD (hy.trans_lt hrρ)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).1]
  -- Step 2: `|f| < μ` on the closed ball of radius `r'` around `y₀`.
  set μ := a * r / 4 with hμ_def
  have hμ : 0 < μ := by positivity
  obtain ⟨ρ', hρ', hρf⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt μ hμ
  set r' := min r (ρ' / 2)
  have hr' : 0 < r' := lt_min hr (half_pos hρ')
  have hr'r : r' ≤ r := min_le_left _ _
  have hr'ρ : r' < ρ' := (min_le_right _ _).trans_lt (half_lt_self hρ')
  have hr'f : ∀ y, dist y y₀ ≤ r' → |f y| < μ := by
    intro y hy
    have h := hρf (hy.trans_lt hr'ρ)
    rwa [Real.dist_eq, hy₀, sub_zero] at h
  -- Step 3: the box, of half-width `r` in direction `j` and `r'` in the others.
  set lo : Fin (m + 1) → ℝ := Fin.insertNth j (y₀ j - r) fun i => y₀ (j.succAbove i) - r'
  set hi : Fin (m + 1) → ℝ := Fin.insertNth j (y₀ j + r) fun i => y₀ (j.succAbove i) + r'
  have hlo_j : lo j = y₀ j - r := Fin.insertNth_apply_same _ _ _
  have hhi_j : hi j = y₀ j + r := Fin.insertNth_apply_same _ _ _
  have hlo_s : ∀ i, lo (j.succAbove i) = y₀ (j.succAbove i) - r' := fun i =>
    Fin.insertNth_apply_succAbove _ _ _ _
  have hhi_s : ∀ i, hi (j.succAbove i) = y₀ (j.succAbove i) + r' := fun i =>
    Fin.insertNth_apply_succAbove _ _ _ _
  have hle : lo ≤ hi := by
    intro k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · rw [hlo_j, hhi_j]
      linarith
    · rw [hlo_s, hhi_s]
      linarith
  have hbox : ∀ y ∈ Icc lo hi, dist y y₀ ≤ r := by
    intro y hy
    rw [dist_pi_le_iff hr.le, Fin.forall_iff_succAbove j]
    refine ⟨?_, fun i => ?_⟩
    · have h1 := hy.1 j
      have h2 := hy.2 j
      rw [hlo_j] at h1
      rw [hhi_j] at h2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · have h1 := hy.1 (j.succAbove i)
      have h2 := hy.2 (j.succAbove i)
      rw [hlo_s] at h1
      rw [hhi_s] at h2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  -- Step 4: `f ≥ μ` on the front face and `f ≤ −μ` on the back face.
  set face : Set (Fin m → ℝ) := Icc (lo ∘ j.succAbove) (hi ∘ j.succAbove) with hface_def
  have hface : ∀ x ∈ face, ∀ i, |x i - y₀ (j.succAbove i)| ≤ r' := by
    intro x hx i
    have h1 := hx.1 i
    have h2 := hx.2 i
    simp only [Function.comp_apply, hlo_s, hhi_s] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hseg : ∀ x ∈ face, ∀ τ, |τ - y₀ j| ≤ r → a / 2 ≤ D (Fin.insertNth j τ x) := by
    intro x hx τ hτ
    exact hrD _ (hball τ x r hτ fun i => (hface x hx i).trans hr'r)
  have hmid : ∀ x ∈ face, |f (Fin.insertNth j (y₀ j) x)| < μ := by
    intro x hx
    refine hr'f _ (hball _ x r' ?_ (hface x hx))
    rw [sub_self, abs_zero]
    exact hr'.le
  have hfront : ∀ x ∈ face, μ ≤ f (Fin.insertNth j (hi j) x) := by
    intro x hx
    have h := mul_sub_le_sub_insertNth hfd j x (c := a / 2) (s := y₀ j) (t := y₀ j + r)
      (by linarith) fun τ hτ => hseg x hx τ (by
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2])
    have hm := (abs_lt.1 (hmid x hx)).1
    rw [hhi_j]
    have : a / 2 * (y₀ j + r - y₀ j) = 2 * μ := by
      rw [hμ_def]
      ring
    linarith
  have hback : ∀ x ∈ face, f (Fin.insertNth j (lo j) x) ≤ -μ := by
    intro x hx
    have h := mul_sub_le_sub_insertNth hfd j x (c := a / 2) (s := y₀ j - r) (t := y₀ j)
      (by linarith) fun τ hτ => hseg x hx τ (by
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2])
    have hm := (abs_lt.1 (hmid x hx)).2
    rw [hlo_j]
    have : a / 2 * (y₀ j - (y₀ j - r)) = 2 * μ := by
      rw [hμ_def]
      ring
    linarith
  -- The volume of a face.
  have hvol : volume.real face = (2 * r') ^ m := by
    have hle' : lo ∘ j.succAbove ≤ hi ∘ j.succAbove := fun i => hle _
    rw [measureReal_def, hface_def, Real.volume_Icc_pi_toReal hle']
    simp only [Function.comp_apply, hlo_s, hhi_s]
    rw [Finset.prod_congr rfl fun i _ => (by ring : y₀ (j.succAbove i) + r' -
      (y₀ (j.succAbove i) - r') = 2 * r'), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨lo, hi, fun i => ?_, fun i => ?_, a / 2 * (2 * r') ^ m, by positivity, μ, hμ,
    fun δ hδ hδμ => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [hlo_j]
      linarith
    · rw [hlo_s]
      linarith
  · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [hhi_j]
      linarith
    · rw [hhi_s]
      linarith
  -- Step 5: the divergence theorem for the field `Φ_δ'(f) eⱼ`.
  set Ψ : ℝ → ℝ := fun t => t / Real.sqrt (t ^ 2 + δ ^ 2) with hΨ_def
  set Ψ' : ℝ → ℝ := fun t => δ ^ 2 / Real.sqrt (t ^ 2 + δ ^ 2) ^ 3 with hΨ'_def
  set F : (Fin (m + 1) → ℝ) → ℝ := fun y => Ψ (f y) with hF_def
  set F' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] ℝ := fun y => Ψ' (f y) • fderiv ℝ f y
  have hF : ∀ y, HasFDerivAt F (F' y) y := fun y =>
    (hasDerivAt_div_sqrt hδ (f y)).comp_hasFDerivAt y (hfd y).hasFDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun y => (hF y).continuousAt
  have hΨ'c : Continuous fun y => Ψ' (f y) :=
    continuous_const.div (((hf.continuous.pow 2).add continuous_const).sqrt.pow 3)
      fun y => by positivity
  have hF'e : ∀ y, F' y e = Ψ' (f y) * D y := fun y => rfl
  have hsum : ∀ y, ∑ k, (e k • F' y) (Pi.single k 1) = Ψ' (f y) * D y := by
    intro y
    rw [Finset.sum_eq_single j]
    · rw [he, Pi.single_eq_same, one_smul]
      exact hF'e y
    · intro k _ hk
      simp [he, hk]
    · simp
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' lo hi hle
    (fun k y => e k * F y) (fun k y => e k • F' y) ∅ countable_empty
    (fun k => (continuous_const.mul hFc).continuousOn) (fun y _ k => (hF y).const_mul (e k))
    (by
      simp only [hsum]
      exact (hΨ'c.mul hDc).integrableOn_Icc)
  simp only [hsum] at hdiv
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [he, hk]) (by simp)] at hdiv
  simp only [he, Pi.single_eq_same, one_mul] at hdiv
  -- The integrand of the face integrals is at least `1`.
  have hfrontc : Continuous fun x : Fin m → ℝ => F (Fin.insertNth j (hi j) x) :=
    hFc.comp (continuous_const.finInsertNth j continuous_id)
  have hbackc : Continuous fun x : Fin m → ℝ => F (Fin.insertNth j (lo j) x) :=
    hFc.comp (continuous_const.finInsertNth j continuous_id)
  have hface_ge : volume.real face ≤
      (∫ x in face, F (Fin.insertNth j (hi j) x)) - ∫ x in face, F (Fin.insertNth j (lo j) x) := by
    rw [← integral_sub hfrontc.integrableOn_Icc hbackc.integrableOn_Icc]
    have h1 : ∫ _ in face, (1 : ℝ) = volume.real face := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← h1]
    refine setIntegral_mono_on continuous_const.integrableOn_Icc
      (hfrontc.sub hbackc).integrableOn_Icc measurableSet_Icc fun x hx => ?_
    have h2 := half_le_div_sqrt hδ ((hδμ.trans (hfront x hx)))
    have h3 := div_sqrt_le_neg_half hδ ((hback x hx).trans (neg_le_neg hδμ))
    simp only [hF_def, hΨ_def]
    linarith
  -- The integrand of the box integral dominates `(a/2) Ψ'(f) ∂ⱼf`.
  have hint_box : IntegrableOn (fun y => Ψ' (f y) * D y) (Icc lo hi) :=
    (hΨ'c.mul hDc).integrableOn_Icc
  have hc_box' : Continuous fun y => δ ^ 2 * D y ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 :=
    (continuous_const.mul (hDc.pow 2)).div
      (((hf.continuous.pow 2).add continuous_const).sqrt.pow 3) fun y => by positivity
  have hint_box' : IntegrableOn
      (fun y => δ ^ 2 * D y ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3) (Icc lo hi) :=
    hc_box'.integrableOn_Icc
  have hpt : ∀ y ∈ Icc lo hi,
      a / 2 * (Ψ' (f y) * D y) ≤ δ ^ 2 * D y ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 := by
    intro y hy
    have hDy := hrD y (hbox y hy)
    have hS : 0 < Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 := by positivity
    have key : a / 2 * D y ≤ D y ^ 2 := by nlinarith
    calc a / 2 * (Ψ' (f y) * D y)
        = a / 2 * D y * (δ ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3) := by
          simp only [hΨ'_def]
          ring
      _ ≤ D y ^ 2 * (δ ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = δ ^ 2 * D y ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 := by ring
  calc a / 2 * (2 * r') ^ m = a / 2 * volume.real face := by rw [hvol]
    _ ≤ a / 2 * ∫ y in Icc lo hi, Ψ' (f y) * D y := by
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left hface_ge (by positivity)
    _ = ∫ y in Icc lo hi, a / 2 * (Ψ' (f y) * D y) := (integral_const_mul _ _).symm
    _ ≤ ∫ y in Icc lo hi, δ ^ 2 * D y ^ 2 / Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 :=
        setIntegral_mono_on (hint_box.const_mul _) hint_box' measurableSet_Icc hpt

/-! ### The nodal lemma -/

/-- The nodal lemma in the case `∂ⱼu(x₀) > 0`: a contradiction. -/
private theorem false_of_fderiv_pos {u : Vec n → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_per : IsPeriodic u) {C : ℝ}
    (hC : ∀ δ : ℝ, 0 < δ →
      ∫ x, δ * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 ∂torusVolume ≤ C)
    {x₀ : Vec n} (hx₀ : u x₀ = 0) (j : Fin n)
    (ha : 0 < fderiv ℝ u x₀ (EuclideanSpace.single j 1)) : False := by
  rcases n with _ | m
  · exact j.elim0
  set L : (Fin (m + 1) → ℝ) ≃L[ℝ] Vec (m + 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).symm
  set f : (Fin (m + 1) → ℝ) → ℝ := fun y => u (WithLp.toLp 2 y) with hf_def
  have hf : ContDiff ℝ 1 f := hu.comp PiLp.contDiff_toLp
  have hfD : ∀ y, fderiv ℝ f y (Pi.single j 1) = (∇ u (WithLp.toLp 2 y)) j := by
    intro y
    rw [gradient_apply, hf_def, show (fun y => u (WithLp.toLp 2 y)) = u ∘ L from rfl,
      L.comp_right_fderiv]
    rfl
  obtain ⟨lo, hi, hlo, hhi, c₀, hc₀, μ, hμ, hbox⟩ :=
    exists_box_le_integral hf (y₀ := WithLp.ofLp x₀) (by simpa [hf_def] using hx₀) (j := j)
      (by rw [hfD]; simpa [gradient_apply] using ha)
  -- For `δ ∈ (0, μ]`, the box estimate and Kato's bound give `c₀ ≤ δ C`.
  have key : ∀ δ, 0 < δ → δ ≤ μ → c₀ ≤ δ * C := by
    intro δ hδ hδμ
    set g : Vec (m + 1) → ℝ :=
      fun x => δ * (δ * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3) with hg_def
    have hgc : Continuous g :=
      continuous_const.mul ((continuous_const.mul ((continuous_gradient hu).norm.pow 2)).div
        (((hu.continuous.pow 2).add continuous_const).sqrt.pow 3) fun x => by positivity)
    have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
    have hgper : IsPeriodic g := fun z x => by
      simp only [hg_def, hu_per z x, isPeriodic_gradient hu_per z x]
    have hDc : Continuous fun y => fderiv ℝ f y (Pi.single j 1) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hc1 : Continuous fun y => δ ^ 2 * fderiv ℝ f y (Pi.single j 1) ^ 2 /
        Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 :=
      (continuous_const.mul (hDc.pow 2)).div
        (((hf.continuous.pow 2).add continuous_const).sqrt.pow 3) fun y => by positivity
    have hint1 : IntegrableOn (fun y => δ ^ 2 * fderiv ℝ f y (Pi.single j 1) ^ 2 /
        Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3) (Icc lo hi) :=
      hc1.integrableOn_Icc
    have hint2 : IntegrableOn (fun y => g (WithLp.toLp 2 y)) (Icc lo hi) :=
      (hgc.comp (PiLp.continuous_toLp 2 _)).integrableOn_Icc
    have hpt : ∀ y ∈ Icc lo hi, δ ^ 2 * fderiv ℝ f y (Pi.single j 1) ^ 2 /
        Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 ≤ g (WithLp.toLp 2 y) := by
      intro y _
      have hS : 0 < Real.sqrt (u (WithLp.toLp 2 y) ^ 2 + δ ^ 2) ^ 3 := by positivity
      have hcoord : (∇ u (WithLp.toLp 2 y)) j ^ 2 ≤ ‖∇ u (WithLp.toLp 2 y)‖ ^ 2 := by
        have h := PiLp.norm_apply_le (∇ u (WithLp.toLp 2 y)) j
        rw [Real.norm_eq_abs] at h
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [hfD]
      simp only [hg_def, hf_def]
      rw [show δ * (δ * ‖∇ u (WithLp.toLp 2 y)‖ ^ 2 /
          Real.sqrt (u (WithLp.toLp 2 y) ^ 2 + δ ^ 2) ^ 3) =
          δ ^ 2 * ‖∇ u (WithLp.toLp 2 y)‖ ^ 2 /
          Real.sqrt (u (WithLp.toLp 2 y) ^ 2 + δ ^ 2) ^ 3 by ring]
      gcongr
    calc c₀ ≤ ∫ y in Icc lo hi, δ ^ 2 * fderiv ℝ f y (Pi.single j 1) ^ 2 /
          Real.sqrt (f y ^ 2 + δ ^ 2) ^ 3 := hbox δ hδ hδμ
      _ ≤ ∫ y in Icc lo hi, g (WithLp.toLp 2 y) :=
          setIntegral_mono_on hint1 hint2 measurableSet_Icc hpt
      _ ≤ ∫ x, g x ∂torusVolume := setIntegral_Icc_le_integral_torus hgc hg0 hgper hlo hhi
      _ = δ * ∫ x, δ * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 ∂torusVolume :=
          integral_const_mul _ _
      _ ≤ δ * C := mul_le_mul_of_nonneg_left (hC δ hδ) hδ.le
  -- `c₀ ≤ δ C` for every small `δ > 0` is impossible.
  set δ := min μ (c₀ / (2 * (|C| + 1)))
  have hδ : 0 < δ := lt_min hμ (by positivity)
  have h1 := key δ hδ (min_le_left _ _)
  have h2 : δ * C ≤ δ * (|C| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) hδ.le
  have h3 : δ * (|C| + 1) ≤ c₀ / 2 := by
    calc δ * (|C| + 1) ≤ c₀ / (2 * (|C| + 1)) * (|C| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c₀ / 2 := by field_simp
  linarith

/-- **The nodal lemma**. If the Kato integrals `∫_{𝕋ⁿ} δ |∇u|²/(u² + δ²)^{3/2}` of a `C¹` periodic
function `u` are bounded by one constant `C` for every `δ > 0`, then every zero of `u` is a critical
point: `u(x) = 0` implies `∇u(x) = 0`. In the Kato–Hopf route it combines with Kato's bound
(`Macroscopic/KatoBound`) to show that every zero of a periodic solution of `eq:stationary-approx`
is a critical point, and then with the Hopf lemma (`Calculus/HopfLemma`) to show that such a
solution has no zero once it is positive somewhere; this replaces the strong maximum principle
cited at l.232–237 of `main-ndim-projection.tex` (commit `1f1676f`). -/
theorem gradient_eq_zero_of_integral_kato_le {u : Vec n → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_per : IsPeriodic u) {C : ℝ}
    (hC : ∀ δ : ℝ, 0 < δ →
      ∫ x, δ * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 ∂torusVolume ≤ C)
    {x : Vec n} (hx : u x = 0) : ∇ u x = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, (∇ u x) j ≠ 0 := by
    by_contra h
    apply hne
    ext j
    simpa using not_not.1 fun hj => h ⟨j, hj⟩
  rw [gradient_apply] at hj
  rcases hj.lt_or_gt with hneg | hpos
  · have hnorm : ∀ y, ‖∇ (fun y => -u y) y‖ = ‖∇ u y‖ := fun y => by simp [gradient]
    refine false_of_fderiv_pos (u := fun y => -u y) hu.neg (fun z y => by simp [hu_per z y])
      (C := C) (fun δ hδ => ?_) (x₀ := x) (by simp [hx]) j ?_
    · simp only [hnorm, neg_sq]
      exact hC δ hδ
    · simpa using neg_pos.2 hneg
  · exact false_of_fderiv_pos hu hu_per hC hx j hpos

end StationaryKFP
