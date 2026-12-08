/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
import Mathlib.Analysis.InnerProductSpace.Calculus
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Kinetic.CommutatorTerms
import StationaryKFP.Kinetic.DifferentiatedEnergy
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Torus.Bounded

/-!
# The commutator term bound

The end of Step 4 of the proof of `lem:smooth-microscopic-x-regularity` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:smooth-microscopic-x-regularity#commutator`, l.2671–2712). For a smooth `ℤⁿ`-periodic `b`,
every `h ∈ 𝒮_M` and `h_k = ∂_{x_k} h`:

- `abs_sum_integral_transportCommutator_mul_le_mul` is `eq:x-commutator-pre-young`
  (l.2671–2692): with `Z = ‖∇_x h‖_𝓗 + ‖∇_y∇_x h‖_𝓗`,
  `|Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗| ≤ C_b ‖∇_x h‖²_𝓗 + C_b (‖∇_y h‖_𝓗 + ‖h‖_𝓗) Z`;
- `abs_sum_integral_transportCommutator_mul_le` is `eq:x-commutator-bound` (l.2693–2712): for
  `0 < ε ≤ ε₀`,
  `|Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗| ≤ (8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗 + C_b (‖∇_x h‖²_𝓗 + ‖∇_y h‖²_𝓗 + ‖h‖²_𝓗)`.

The commutator `[∂_k, 𝒯]h` is `transportCommutator`, the expansion
`eq:x-transport-commutator-expanded` (l.2533–2543). The `𝓗`-norms are integrals over
`gaussianPhaseMeasure`, as in `StationaryKFP.Kinetic.CommutatorTerms`: `‖h‖²_𝓗 = ∫ h²`,
`‖∇_y h‖²_𝓗 = ∫ |∇_y h|²`, `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`; an
unsquared norm is the square root of the squared one.

*Combining the three term bounds* (l.2671). The pairing of the commutator with `h_k` splits into
the pairings of its three terms, which are bounded in `StationaryKFP.Kinetic.CommutatorTerms`.
The split needs the three pairings to converge. The first and the third converge by the pointwise
bounds `|(∂_k b)·∇_x h| ≤ ‖D_x b‖_∞ |Dh|`, `|h_k| ≤ |Dh|` and `|∂_k W| ≤ C_b (1 + |y|)²`
(`eq:B-W-bounds`, l.1174–1180), since `|Dh|`, `(1 + |y|)² |h|` and `h_k` lie in `𝓗` for
`h ∈ 𝒮_M`. The pairing of the commutator converges (`integrable_transportCommutator_mul`), hence
so does the second one. The constant is `max C₁ (C₂ + C₃)` for the constants `C₁, C₂, C₃` of the
three terms.

*The Young step* (l.2693–2694). With `A = ‖∇_y h‖_𝓗 + ‖h‖_𝓗`, `X = ‖∇_x h‖_𝓗` and
`Y = ‖∇_y∇_x h‖_𝓗`, Young's inequality gives `C A Y ≤ (8ε)⁻¹ Y² + 2ε C² A²` and
`C A X ≤ (C / 2)(A² + X²)`, and `A² ≤ 2 (‖∇_y h‖²_𝓗 + ‖h‖²_𝓗)`. This leaves the factor `ε` in front
of `A²`, which the source absorbs into `C_b` on the bounded range `0 < ε ≤ ε_b` of the lemma
(l.2488). The Lean statement makes that range explicit: the constant is chosen after the upper
bound `ε₀` of `ε`, since `C_b` may depend on `ε_b`, but before `ε` and `h`. One can take
`2 C + 4 max(ε₀, 0) C²`, where `C` is the constant of `eq:x-commutator-pre-young`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Partial derivatives in the position -/

/-- The derivative of `x' ↦ F(x', y)` is the derivative of `F` in the `x`-directions. -/
private theorem hasFDerivAt_fiber_fst {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun x' => F (x', y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

/-- `∂_v F(·, y)(x) = DF(x, y)(v, 0)`. -/
private theorem fderiv_fiber_fst_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun x' => F (x', y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  rw [(hasFDerivAt_fiber_fst hF).fderiv]
  rfl

/-- `‖D_x F‖ ≤ ‖DF‖`. -/
private theorem norm_fderiv_fiber_fst_le {F : Vec n × Vec n → ℝ} {p : Vec n × Vec n}
    (hF : DifferentiableAt ℝ F p) :
    ‖fderiv ℝ (fun x' => F (x', p.2)) p.1‖ ≤ ‖fderiv ℝ F p‖ := by
  rw [(hasFDerivAt_fiber_fst hF).fderiv]
  calc ‖(fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))‖
      ≤ ‖fderiv ℝ F p‖ * ‖ContinuousLinearMap.inl ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ F p‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inl_le_one ℝ (Vec n) (Vec n)
    _ = ‖fderiv ℝ F p‖ := mul_one _

/-- `|∇_x f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_fst_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun x' => f (x', p.2)) p.1‖ ≤ ‖fderiv ℝ f p‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_fiber_fst_le (hf p)

private theorem continuous_gradient_fiber_fst {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun x' => f (x', p.2)) p.1 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fun p : Vec n × Vec n => (hasFDerivAt_fiber_fst (hd p)).fderiv]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private theorem contDiff_transportWeight {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (transportWeight b) :=
  ContDiff.inner ℝ contDiff_snd ((((contDiff_infty_iff_fderiv.1 hb).2).comp
    contDiff_fst).clm_apply ((hb.comp contDiff_fst).add contDiff_snd))

/-! ## Convergence of the pairings of the first and third terms -/

/-- The pairing `⟨(∂_k b)·∇_x h, h_k⟩_𝓗` converges. -/
private theorem integrable_inner_fderiv_gradient_mul {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {h : Vec n × Vec n → ℝ} (hh : MemSM h) (k : Fin n) :
    Integrable (fun p => ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1),
      ∇ (fun x' => h (x', p.2)) p.1⟫ * positionPartial k h p) gaussianPhaseMeasure := by
  have hk := (memSM_positionPartial hh k).1.continuous
  obtain ⟨hs, -, hL⟩ := hh
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  obtain ⟨K, hK0, hK⟩ := hb_per.exists_norm_iteratedFDeriv_le hb 1
  simp only [norm_iteratedFDeriv_one] at hK
  have he : ‖(EuclideanSpace.single k (1 : ℝ) : Vec n)‖ = 1 := by simp
  have h01 : MemLp (fun p => ‖fderiv ℝ h p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 1
  have cT : Continuous fun p : Vec n × Vec n =>
      ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫ :=
    (((hb.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_const).inner
      (continuous_gradient_fiber_fst (hs.of_le (by simp)))
  refine ((h01.integrable_mul h01).const_mul K).mono' (cT.mul hk).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hpk : |positionPartial k h p| ≤ ‖fderiv ℝ h p‖ := by
    have h₁ := (fderiv ℝ (fun x' => h (x', p.2)) p.1).le_opNorm (EuclideanSpace.single k 1)
    rw [he, mul_one, Real.norm_eq_abs] at h₁
    exact h₁.trans (norm_fderiv_fiber_fst_le (hd p))
  have e₁ : |⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫| ≤
      K * ‖fderiv ℝ h p‖ := by
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ?_ (norm_gradient_fiber_fst_le hd p) (norm_nonneg _) hK0)
    have h₁ := (fderiv ℝ b p.1).le_opNorm (EuclideanSpace.single k 1)
    rw [he, mul_one] at h₁
    exact h₁.trans (hK p.1)
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  calc _ ≤ K * ‖fderiv ℝ h p‖ * ‖fderiv ℝ h p‖ :=
        mul_le_mul e₁ hpk (abs_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
    _ = K * (‖fderiv ℝ h p‖ * ‖fderiv ℝ h p‖) := by ring

/-- The pairing `⟨(∂_k W) h, h_k⟩_𝓗` converges. -/
private theorem integrable_fderiv_transportWeight_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (k : Fin n) :
    Integrable (fun p => fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1
      (EuclideanSpace.single k 1) * h p * positionPartial k h p) gaussianPhaseMeasure := by
  have hk := memSM_positionPartial hh k
  have hk0 : MemLp (fun p => ‖positionPartial k h p‖) 2 gaussianPhaseMeasure := by
    simpa using hk.2.2 0 0
  obtain ⟨hs, -, hL⟩ := hh
  have hW := contDiff_transportWeight hb
  have hWd : Differentiable ℝ (transportWeight b) := hW.differentiable (by simp)
  obtain ⟨CW, hCW⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 1
  simp only [norm_iteratedFDeriv_one] at hCW
  have he : ‖(EuclideanSpace.single k (1 : ℝ) : Vec n)‖ = 1 := by simp
  have h20 : MemLp (fun p => (1 + ‖p.2‖) ^ 2 * ‖h p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 2 0
  have cP : Continuous fun p : Vec n × Vec n =>
      fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1) := by
    have heq : (fun p : Vec n × Vec n =>
        fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1)) =
        fun p => fderiv ℝ (transportWeight b) p (EuclideanSpace.single k 1, 0) :=
      funext fun p => fderiv_fiber_fst_apply (hWd p) _
    rw [heq]
    exact (hW.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ((h20.integrable_mul hk0).const_mul CW).mono'
    ((cP.mul hs.continuous).mul hk.1.continuous).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have e₃ : |fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1)| ≤
      CW * (1 + ‖p.2‖) ^ 2 := by
    have h₁ := (fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1).le_opNorm
      (EuclideanSpace.single k 1)
    rw [he, mul_one, Real.norm_eq_abs] at h₁
    exact h₁.trans (hCW p.1 p.2)
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  calc _ ≤ CW * (1 + ‖p.2‖) ^ 2 * |h p| * |positionPartial k h p| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e₃ (abs_nonneg _)) (abs_nonneg _)
    _ = CW * ((1 + ‖p.2‖) ^ 2 * |h p| * |positionPartial k h p|) := by ring

/-! ## Real inequalities -/

/-- The combination of the three term bounds (l.2671): `|S₁ − S₂ + S₃|` is at most
`C X + C (A + a) Z` with `C = max C₁ (C₂ + C₃)`. -/
private theorem abs_sub_add_le_max_mul {C₁ C₂ C₃ S₁ S₂ S₃ X A a Z : ℝ} (hC₂ : 0 ≤ C₂)
    (hX : 0 ≤ X) (hA : 0 ≤ A) (ha : 0 ≤ a) (hZ : 0 ≤ Z) (h₁ : |S₁| ≤ C₁ * X)
    (h₂ : |S₂| ≤ C₂ * A * Z) (h₃ : |S₃| ≤ C₃ * (a + A) * Z) :
    |S₁ - S₂ + S₃| ≤ max C₁ (C₂ + C₃) * X + max C₁ (C₂ + C₃) * (A + a) * Z := by
  have e₁ : C₁ * X ≤ max C₁ (C₂ + C₃) * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  have e₂ : C₂ * A * Z ≤ C₂ * (A + a) * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) hC₂) hZ
  have e₃ : (C₂ + C₃) * ((A + a) * Z) ≤ max C₁ (C₂ + C₃) * ((A + a) * Z) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (add_nonneg hA ha) hZ)
  have habs : |S₁ - S₂ + S₃| ≤ |S₁| + |S₂| + |S₃| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

/-- The Young step of l.2693–2712, for real numbers: if `0 < ε ≤ ε'`, then
`C X + C (√A + √a)(√X + √Y) ≤ (8ε)⁻¹ Y + (2C + 4ε' C²)(X + A + a)`. -/
private theorem mul_add_mul_sqrt_le {C ε ε' X Y A a : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hεle : ε ≤ ε') (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A) (ha : 0 ≤ a) :
    C * X + C * (Real.sqrt A + Real.sqrt a) * (Real.sqrt X + Real.sqrt Y) ≤
      (8 * ε)⁻¹ * Y + (2 * C + 4 * ε' * C ^ 2) * (X + A + a) := by
  have hX2 := Real.sq_sqrt hX
  have hY2 := Real.sq_sqrt hY
  have hA2 := Real.sq_sqrt hA
  have ha2 := Real.sq_sqrt ha
  set x := Real.sqrt X
  set y := Real.sqrt Y
  set α := Real.sqrt A
  set β := Real.sqrt a
  have hε' : 0 ≤ ε' := hε.le.trans hεle
  have f₁ : (α + β) ^ 2 ≤ 2 * (A + a) := by linarith [sq_nonneg (α - β)]
  -- The factor `‖∇_x h‖_𝓗`.
  have f₂ : C * (α + β) * x ≤ C * (A + a) + C * X / 2 := by
    have g : (α + β) * x ≤ A + a + X / 2 := by linarith [sq_nonneg (α + β - x)]
    have := mul_le_mul_of_nonneg_left g hC
    linarith
  -- The factor `‖∇_y∇_x h‖_𝓗`: Young's inequality with the weight `(8ε)⁻¹`.
  have hc : (8 * ε)⁻¹ * (8 * ε) = 1 := inv_mul_cancel₀ (by positivity)
  have f₃ : C * (α + β) * y ≤ (8 * ε)⁻¹ * Y + 2 * ε * (C * (α + β)) ^ 2 := by
    have key : (8 * ε)⁻¹ * Y + 2 * ε * (C * (α + β)) ^ 2 - C * (α + β) * y =
        (8 * ε)⁻¹ * (y - 4 * ε * (C * (α + β))) ^ 2 := by
      rw [← hY2]
      linear_combination (C * (α + β) * y - 2 * ε * (C * (α + β)) ^ 2) * hc
    have : 0 ≤ (8 * ε)⁻¹ * (y - 4 * ε * (C * (α + β))) ^ 2 := by positivity
    linarith
  -- The bounded range `ε ≤ ε'` absorbs the factor `ε`.
  have f₄ : 2 * ε * (C * (α + β)) ^ 2 ≤ 4 * ε' * C ^ 2 * (A + a) := by
    have g : ε * (C ^ 2 * (α + β) ^ 2) ≤ ε' * (C ^ 2 * (2 * (A + a))) :=
      mul_le_mul hεle (mul_le_mul_of_nonneg_left f₁ (sq_nonneg _)) (by positivity) hε'
    linarith
  have f₅ : 0 ≤ C * X := mul_nonneg hC hX
  have f₆ : 0 ≤ C * (A + a) := mul_nonneg hC (add_nonneg hA ha)
  have f₇ : 0 ≤ ε' * C ^ 2 * X := by positivity
  linarith

/-! ## The commutator bounds -/

/-- **The commutator bound before Young's inequality** `eq:x-commutator-pre-young` (graph node
`lem:smooth-microscopic-x-regularity#commutator`, l.2671–2692 of `main-ndim-projection.tex`):
for a smooth `ℤⁿ`-periodic `b` there is `C_b ≥ 0`, chosen before `h`, such that for every
`h ∈ 𝒮_M`, with `h_k = ∂_{x_k} h` and `Z = ‖∇_x h‖_𝓗 + ‖∇_y∇_x h‖_𝓗`,
`|Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗| ≤ C_b ‖∇_x h‖²_𝓗 + C_b (‖∇_y h‖_𝓗 + ‖h‖_𝓗) Z`,
where `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. -/
theorem abs_sum_integral_transportCommutator_mul_le_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∑ k, ∫ p, transportCommutator b k h p * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        C * ∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
          + C * (Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∫ p, h p ^ 2 ∂gaussianPhaseMeasure))
            * (Real.sqrt (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                  ∂gaussianPhaseMeasure)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_sum_integral_inner_fderiv_gradient_mul_le hb hb_per
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_sum_integral_inner_fderiv_transportCoeff_mul_le hb hb_per
  obtain ⟨C₃, -, hC₃⟩ := abs_sum_integral_fderiv_transportWeight_mul_le hb hb_per
  refine ⟨max C₁ (C₂ + C₃), hC₁0.trans (le_max_left _ _), fun h hh => ?_⟩
  have hsplit : ∀ k : Fin n,
      ∫ p, transportCommutator b k h p * positionPartial k h p ∂gaussianPhaseMeasure =
        ∫ p, ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫
            * positionPartial k h p ∂gaussianPhaseMeasure
          - ∫ p, ⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1
              (EuclideanSpace.single k 1), ∇ (fun y => h (p.1, y)) p.2⟫
            * positionPartial k h p ∂gaussianPhaseMeasure
          + ∫ p, fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1
              (EuclideanSpace.single k 1) * h p * positionPartial k h p
            ∂gaussianPhaseMeasure := by
    intro k
    have i₁ := integrable_inner_fderiv_gradient_mul hb hb_per hh k
    have i₃ := integrable_fderiv_transportWeight_mul hb hb_per hh k
    have i₂ : Integrable (fun p => ⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1
        (EuclideanSpace.single k 1), ∇ (fun y => h (p.1, y)) p.2⟫ * positionPartial k h p)
        gaussianPhaseMeasure := by
      refine ((i₁.add i₃).sub (integrable_transportCommutator_mul hb hb_per hh k)).congr
        (Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, transportCommutator]
      ring
    simp only [transportCommutator, add_mul, sub_mul]
    rw [integral_add (i₁.sub' i₂) i₃, integral_sub i₁ i₂]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  exact abs_sub_add_le_max_mul hC₂0
    (Finset.sum_nonneg fun k _ => integral_nonneg fun p => sq_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hC₁ h hh)
    (hC₂ h hh) (hC₃ h hh)

/-- **The commutator bound** `eq:x-commutator-bound` (graph node
`lem:smooth-microscopic-x-regularity#commutator`, l.2693–2712 of `main-ndim-projection.tex`):
for a smooth `ℤⁿ`-periodic `b` and every `ε₀` there is `C_b ≥ 0`, chosen before `ε` and `h`, such
that for `0 < ε ≤ ε₀` and every `h ∈ 𝒮_M`, with `h_k = ∂_{x_k} h`,
`|Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗| ≤ (8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗 + C_b (‖∇_x h‖²_𝓗 + ‖∇_y h‖²_𝓗 + ‖h‖²_𝓗)`,
where `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. The bound `ε₀` plays the
role of `ε_b` in the hypothesis `0 < ε ≤ ε_b` of `lem:smooth-microscopic-x-regularity`
(l.2488): Young's inequality leaves a factor `ε` in front of `(‖∇_y h‖_𝓗 + ‖h‖_𝓗)²`, which the
constant absorbs on the bounded range. -/
theorem abs_sum_integral_transportCommutator_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∑ k, ∫ p, transportCommutator b k h p * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        (8 * ε)⁻¹ * ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
            ∂gaussianPhaseMeasure
          + C * (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
            + ∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure
            + ∫ p, h p ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := abs_sum_integral_transportCommutator_mul_le_mul hb hb_per
  refine ⟨2 * C₀ + 4 * max ε₀ 0 * C₀ ^ 2, by positivity, fun ε hε hεle h hh => ?_⟩
  exact (hC₀ h hh).trans (mul_add_mul_sqrt_le hC₀0 hε (hεle.trans (le_max_left _ _))
    (Finset.sum_nonneg fun k _ => integral_nonneg fun p => sq_nonneg _)
    (Finset.sum_nonneg fun k _ => integral_nonneg fun p => sq_nonneg _)
    (integral_nonneg fun p => sq_nonneg _) (integral_nonneg fun p => sq_nonneg _))

end StationaryKFP
