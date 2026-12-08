/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Gaussian.PolynomialEstimates
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Torus.Bounded

/-!
# The three terms of the commutator pairing

Step 4 of the proof of `lem:smooth-microscopic-x-regularity` in `main-ndim-projection.tex`
(commit `1f1676f`; graph node `lem:smooth-microscopic-x-regularity#commutator`, l.2614–2670).
With `h_k = ∂_{x_k} h`, the expansion `eq:x-transport-commutator-expanded` (l.2533–2543) of the
commutator `[∂_k, 𝒯]h = (∂_k b)·∇_x h − (∂_k 𝓑)·∇_y h + (∂_k W) h` (`transportCommutator`)
leaves three pairings with `h_k` in `𝓗 = L²(M(y) dx dy)` (`gaussianPhaseMeasure`) to estimate
(l.2621–2622). For a smooth `ℤⁿ`-periodic `b` and every `h ∈ 𝒮_M`:

- `abs_sum_integral_inner_fderiv_gradient_mul_le` (l.2623–2631):
  `|Σ_k ⟨(∂_k b)·∇_x h, h_k⟩_𝓗| ≤ C_b ‖∇_x h‖²_𝓗`;
- `abs_sum_integral_inner_fderiv_transportCoeff_mul_le` (l.2632–2650):
  `|Σ_k ⟨(∂_k 𝓑)·∇_y h, h_k⟩_𝓗| ≤ C_b ‖∇_y h‖_𝓗 (‖∇_x h‖_𝓗 + ‖∇_y∇_x h‖_𝓗)`;
- `abs_sum_integral_fderiv_transportWeight_mul_le` (l.2651–2670):
  `|Σ_k ⟨(∂_k W) h, h_k⟩_𝓗| ≤ C_b (‖h‖_𝓗 + ‖∇_y h‖_𝓗)(‖∇_x h‖_𝓗 + ‖∇_y∇_x h‖_𝓗)`.

Each constant is chosen before `h`. It depends only on `n` and on bounds for the first
`x`-derivatives of `b`, `𝓑` and `W`: `D_x b` is bounded because `b` is smooth and periodic, and
`|∂_k 𝓑| ≤ C_b (1 + |y|)`, `|∂_k W| ≤ C_b (1 + |y|)²` (l.2615–2620) are `eq:B-W-bounds`
(l.1174–1180) with one `x`-derivative. The `𝓗`-norms are integrals over `gaussianPhaseMeasure`:
`‖h‖²_𝓗 = ∫ h²`, `‖∇_y h‖²_𝓗 = ∫ |∇_y h|²`, `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and
`‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`; an unsquared norm is the square root of the squared one.
The functions `h_k` belong to `𝒮_M` (`memSM_positionPartial`), one of the classical facts on
`𝒮_M` recorded at l.2135–2136 (`x`-differentiations and polynomial velocity moment pairings).

*First term.* Pointwise, `|⟨∂_k b, ∇_x h⟩| ≤ K |∇_x h|` for a bound `K` of `‖D_x b‖`,
`|h_k| ≤ |∇_x h|` and `|∇_x h|² = Σ_j h_j²`. The constant is `n K`.

*Second term.* The source applies `eq:gaussian-linear-pair` (l.2236–2246) with `P₁ = ∂_k 𝓑_j`,
`f = ∂_{y_j} h` and `g = h_k`, and sums over `j` and `k` (l.2633–2635). The proof here runs the
proof of `eq:gaussian-linear-pair` (l.2287–2288) once for the vector `f = ∇_y h`:
`|⟨∂_k 𝓑, ∇_y h⟩ h_k| ≤ C_b |∇_y h| (1 + |y|)|h_k|`, then the Cauchy–Schwarz inequality in `𝓗`
and the one-weight bound `eq:gaussian-one-weight` (l.2217–2227) for `g = h_k`.

*Third term.* `eq:gaussian-quadratic-pair` (l.2247–2260) with `P₂ = ∂_k W`, `f = h` and `g = h_k`,
which splits the quadratic weight between `h` and `h_k` (l.2651–2652).

The sums over `k` use `‖h_k‖_𝓗 ≤ ‖∇_x h‖_𝓗` and `‖∇_y h_k‖_𝓗 ≤ ‖∇_y∇_x h‖_𝓗`, at the price of a
factor `n` in the constants.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Square integrable functions -/

/-- `‖u‖₂ = (∫ |u|²)^{1/2}` for `u ∈ L²`. -/
private theorem toReal_eLpNorm_eq_sqrt {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {u : α → F} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal = Real.sqrt (∫ a, ‖u a‖ ^ 2 ∂μ) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  norm_num

/-- `‖u‖₂ = (∫ u²)^{1/2}` for real `u ∈ L²`. -/
private theorem toReal_eLpNorm_eq_sqrt_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal = Real.sqrt (∫ a, u a ^ 2 ∂μ) := by
  simp only [toReal_eLpNorm_eq_sqrt hu, Real.norm_eq_abs, sq_abs]

/-- **Cauchy–Schwarz** in `L²`: `∫ |u| |w| ≤ ‖u‖₂ ‖w‖₂`. -/
private theorem integral_norm_mul_norm_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {u : α → E} {w : α → F}
    (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    ∫ a, ‖u a‖ * ‖w a‖ ∂μ ≤ (eLpNorm u 2 μ).toReal * (eLpNorm w 2 μ).toReal := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun a => ‖u a‖)
    (g := fun a => ‖w a‖) Real.HolderConjugate.two_two (by simpa using hu.norm)
    (by simpa using hw.norm)
  simp only [norm_norm] at h
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hw.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simpa [one_div] using h

/-- `∑ₖ (√aₖ + √bₖ) ≤ n (√(∑ₖ aₖ) + √(∑ₖ bₖ))` for nonnegative `aₖ` and `bₖ`. -/
private theorem sum_sqrt_add_sqrt_le {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) :
    ∑ k, (Real.sqrt (a k) + Real.sqrt (b k)) ≤
      n * (Real.sqrt (∑ k, a k) + Real.sqrt (∑ k, b k)) := by
  calc ∑ k, (Real.sqrt (a k) + Real.sqrt (b k))
      ≤ ∑ _k : Fin n, (Real.sqrt (∑ k, a k) + Real.sqrt (∑ k, b k)) :=
        Finset.sum_le_sum fun k _ => add_le_add
          (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ k)))
          (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ k)))
    _ = n * (Real.sqrt (∑ k, a k) + Real.sqrt (∑ k, b k)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Partial derivatives -/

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

/-- The `y`-derivative of `f` at `p` is the Fréchet derivative of `f` in the `y`-directions. -/
private theorem fderiv_fiber_snd_eq {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) :
    fderiv ℝ (fun y => f (p.1, y)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) :=
  ((hf p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- `|∇_y f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_snd_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun y => f (p.1, y)) p.2‖ ≤ ‖fderiv ℝ f p‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, fderiv_fiber_snd_eq hf p]
  calc ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖
      ≤ ‖fderiv ℝ f p‖ * ‖ContinuousLinearMap.inr ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f p‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inr_le_one ℝ (Vec n) (Vec n)
    _ = ‖fderiv ℝ f p‖ := mul_one _

private theorem continuous_gradient_fiber_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun y => f (p.1, y)) p.2 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fderiv_fiber_snd_eq hd]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- The components of the gradient are the partial derivatives. -/
private theorem gradient_apply_eq_fderiv (g : Vec n → ℝ) (y : Vec n) (i : Fin n) :
    (∇ g y) i = fderiv ℝ g y (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private theorem contDiff_transportWeight {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (transportWeight b) :=
  ContDiff.inner ℝ contDiff_snd ((((contDiff_infty_iff_fderiv.1 hb).2).comp
    contDiff_fst).clm_apply ((hb.comp contDiff_fst).add contDiff_snd))

/-! ## Consequences of `f ∈ 𝒮_M` -/

private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

private theorem memLp_one_add_norm_mul_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp (fun p => (1 + ‖p.2‖) * f p) 2 gaussianPhaseMeasure := by
  have h := hf.2.2 1 0
  simp only [pow_one, norm_iteratedFDeriv_zero] at h
  refine h.of_le ((continuous_const.add (continuous_norm.comp continuous_snd)).mul
    hf.1.continuous).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, norm_norm]

private theorem memLp_gradient_fiber_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp (fun p => ∇ (fun y => f (p.1, y)) p.2) 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 1
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at h
  refine h.of_le (continuous_gradient_fiber_snd (hf.1.of_le (by simp))).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_norm]
  exact norm_gradient_fiber_snd_le (hf.1.differentiable (by simp)) p

/-- The one-weight bound `eq:gaussian-one-weight` with a nonnegative constant and the norms
written as square roots of integrals. -/
private theorem exists_toReal_eLpNorm_one_add_norm_mul_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec n × Vec n → ℝ, MemSM f →
      (eLpNorm (fun p => (1 + ‖p.2‖) * f p) 2 gaussianPhaseMeasure).toReal ≤
        C * (Real.sqrt (∫ p, f p ^ 2 ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure)) := by
  obtain ⟨C, hC⟩ := eLpNorm_one_add_norm_mul_le (n := n)
  refine ⟨max C 0, le_max_right _ _, fun f hf => ?_⟩
  have h₁ := memLp_of_memSM hf
  have h₂ := memLp_gradient_fiber_of_memSM hf
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨h₁.eLpNorm_ne_top, h₂.eLpNorm_ne_top⟩)) (hC f hf)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_add h₁.eLpNorm_ne_top
    h₂.eLpNorm_ne_top, toReal_eLpNorm_eq_sqrt_sq h₁, toReal_eLpNorm_eq_sqrt h₂]

/-! ## The three term bounds -/

/-- **The first commutator term** (graph node `lem:smooth-microscopic-x-regularity#commutator`,
l.2623–2631 of `main-ndim-projection.tex`): for a smooth `ℤⁿ`-periodic `b` there is `C_b ≥ 0`,
chosen before `h`, with `|Σ_k ⟨(∂_k b)·∇_x h, h_k⟩_𝓗| ≤ C_b ‖∇_x h‖²_𝓗` for every `h ∈ 𝒮_M`,
where `h_k = ∂_{x_k} h` and `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²`. This term has no `y`-weight. -/
theorem abs_sum_integral_inner_fderiv_gradient_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∑ k, ∫ p, ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫
          * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        C * ∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure := by
  obtain ⟨K, hK0, hK⟩ := hb_per.exists_norm_iteratedFDeriv_le hb 1
  simp only [norm_iteratedFDeriv_one] at hK
  refine ⟨n * K, by positivity, fun h hh => ?_⟩
  have hsq : ∀ j : Fin n, Integrable (fun p => positionPartial j h p ^ 2) gaussianPhaseMeasure :=
    fun j => (memLp_of_memSM (memSM_positionPartial hh j)).integrable_sq
  have hint : Integrable (fun p => K * ∑ j, positionPartial j h p ^ 2) gaussianPhaseMeasure :=
    (integrable_finsetSum _ fun j _ => hsq j).const_mul K
  have hpt : ∀ (k : Fin n) (p : Vec n × Vec n),
      ‖⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫
        * positionPartial k h p‖ ≤ K * ∑ j, positionPartial j h p ^ 2 := by
    intro k p
    have hcoord : ∀ j, positionPartial j h p = (∇ (fun x' => h (x', p.2)) p.1) j :=
      fun j => (gradient_apply_eq_fderiv _ _ j).symm
    have hsum : ∑ j, positionPartial j h p ^ 2 = ‖∇ (fun x' => h (x', p.2)) p.1‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [hcoord j]
    have he : ‖(EuclideanSpace.single k (1 : ℝ) : Vec n)‖ = 1 := by simp
    have hu : ‖fderiv ℝ b p.1 (EuclideanSpace.single k 1)‖ ≤ K := by
      have h₁ := (fderiv ℝ b p.1).le_opNorm (EuclideanSpace.single k 1)
      rw [he, mul_one] at h₁
      exact h₁.trans (hK p.1)
    rw [hsum, norm_mul, hcoord k]
    calc _ ≤ K * ‖∇ (fun x' => h (x', p.2)) p.1‖ * ‖∇ (fun x' => h (x', p.2)) p.1‖ :=
          mul_le_mul ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (PiLp.norm_apply_le _ k)
            (norm_nonneg _) (by positivity)
      _ = K * ‖∇ (fun x' => h (x', p.2)) p.1‖ ^ 2 := by ring
  have hk : ∀ k : Fin n,
      |∫ p, ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫
        * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        ∫ p, K * ∑ j, positionPartial j h p ^ 2 ∂gaussianPhaseMeasure := fun k => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hint (Eventually.of_forall (hpt k))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => hsq j]
  ring

/-- **The second commutator term** (graph node `lem:smooth-microscopic-x-regularity#commutator`,
l.2632–2650 of `main-ndim-projection.tex`): for a smooth `ℤⁿ`-periodic `b` there is `C_b ≥ 0`,
chosen before `h`, with
`|Σ_k ⟨(∂_k 𝓑)·∇_y h, h_k⟩_𝓗| ≤ C_b ‖∇_y h‖_𝓗 (‖∇_x h‖_𝓗 + ‖∇_y∇_x h‖_𝓗)` for every
`h ∈ 𝒮_M`, where `h_k = ∂_{x_k} h`, `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and
`‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. The weight `∂_k 𝓑` is linear in `y`. -/
theorem abs_sum_integral_inner_fderiv_transportCoeff_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∑ k, ∫ p, ⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1
            (EuclideanSpace.single k 1), ∇ (fun y => h (p.1, y)) p.2⟫
          * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        C * Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure)
          * (Real.sqrt (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) := by
  obtain ⟨CB, hCB⟩ := norm_iteratedFDeriv_transportCoeff_le hb hb_per 1
  simp only [norm_iteratedFDeriv_one] at hCB
  have hCB0 : 0 ≤ CB := by simpa using (norm_nonneg _).trans (hCB 0 0)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_toReal_eLpNorm_one_add_norm_mul_le (n := n)
  refine ⟨n * (CB * C₁), by positivity, fun h hh => ?_⟩
  have hGL := memLp_gradient_fiber_of_memSM hh
  have hk : ∀ k : Fin n,
      |∫ p, ⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1 (EuclideanSpace.single k 1),
          ∇ (fun y => h (p.1, y)) p.2⟫ * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        CB * C₁ * Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure)
          * (Real.sqrt (∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) := by
    intro k
    have hhk := memSM_positionPartial hh k
    have hwL := memLp_one_add_norm_mul_of_memSM hhk
    have he : ‖(EuclideanSpace.single k (1 : ℝ) : Vec n)‖ = 1 := by simp
    have hint : Integrable (fun p => CB * (‖∇ (fun y => h (p.1, y)) p.2‖ *
        ‖(1 + ‖p.2‖) * positionPartial k h p‖)) gaussianPhaseMeasure :=
      (hGL.norm.integrable_mul hwL.norm).const_mul CB
    have hpt : ∀ p : Vec n × Vec n,
        ‖⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1 (EuclideanSpace.single k 1),
          ∇ (fun y => h (p.1, y)) p.2⟫ * positionPartial k h p‖ ≤
        CB * (‖∇ (fun y => h (p.1, y)) p.2‖ * ‖(1 + ‖p.2‖) * positionPartial k h p‖) := by
      intro p
      have hu : ‖fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1
          (EuclideanSpace.single k 1)‖ ≤ CB * (1 + ‖p.2‖) := by
        have h₁ := (fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1).le_opNorm
          (EuclideanSpace.single k 1)
        rw [he, mul_one] at h₁
        exact h₁.trans (hCB p.1 p.2)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖p.2‖)]
      calc _ ≤ CB * (1 + ‖p.2‖) * ‖∇ (fun y => h (p.1, y)) p.2‖ * ‖positionPartial k h p‖ :=
            mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (norm_nonneg _)
        _ = CB * (‖∇ (fun y => h (p.1, y)) p.2‖ * ((1 + ‖p.2‖) * ‖positionPartial k h p‖)) := by
            ring
    have hone := hC₁ _ hhk
    calc _ ≤ ∫ p, CB * (‖∇ (fun y => h (p.1, y)) p.2‖ * ‖(1 + ‖p.2‖) * positionPartial k h p‖)
          ∂gaussianPhaseMeasure := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
      _ = CB * ∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ * ‖(1 + ‖p.2‖) * positionPartial k h p‖
          ∂gaussianPhaseMeasure := integral_const_mul _ _
      _ ≤ CB * ((eLpNorm (fun p => ∇ (fun y => h (p.1, y)) p.2) 2 gaussianPhaseMeasure).toReal *
            (eLpNorm (fun p => (1 + ‖p.2‖) * positionPartial k h p) 2
              gaussianPhaseMeasure).toReal) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le hGL hwL) hCB0
      _ ≤ CB * (Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure) *
            (C₁ * (Real.sqrt (∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure)
              + Real.sqrt (∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                  ∂gaussianPhaseMeasure)))) := by
          rw [toReal_eLpNorm_eq_sqrt hGL]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg _))
            hCB0
      _ = _ := by ring
  have hX : ∀ k : Fin n, 0 ≤ ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure :=
    fun k => integral_nonneg fun p => sq_nonneg _
  have hY : ∀ k : Fin n,
      0 ≤ ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure :=
    fun k => integral_nonneg fun p => sq_nonneg _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [← Finset.mul_sum]
  have hc : 0 ≤ CB * C₁ *
      Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure) := by positivity
  exact (mul_le_mul_of_nonneg_left (sum_sqrt_add_sqrt_le hX hY) hc).trans_eq (by ring)

/-- **The third commutator term** (graph node `lem:smooth-microscopic-x-regularity#commutator`,
l.2651–2670 of `main-ndim-projection.tex`): for a smooth `ℤⁿ`-periodic `b` there is `C_b ≥ 0`,
chosen before `h`, with
`|Σ_k ⟨(∂_k W) h, h_k⟩_𝓗| ≤ C_b (‖h‖_𝓗 + ‖∇_y h‖_𝓗)(‖∇_x h‖_𝓗 + ‖∇_y∇_x h‖_𝓗)` for every
`h ∈ 𝒮_M`, where `h_k = ∂_{x_k} h`, `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and
`‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. The quadratic weight `∂_k W` is split between `h` and
`h_k`. -/
theorem abs_sum_integral_fderiv_transportWeight_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∑ k, ∫ p, fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1
            (EuclideanSpace.single k 1) * h p * positionPartial k h p
          ∂gaussianPhaseMeasure| ≤
        C * (Real.sqrt (∫ p, h p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure))
          * (Real.sqrt (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) := by
  obtain ⟨CW, hCW⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 1
  simp only [norm_iteratedFDeriv_one] at hCW
  obtain ⟨C₂, hC₂⟩ := abs_integral_quadratic_pair_le (n := n) CW
  have hW : ContDiff ℝ ∞ (transportWeight b) := contDiff_transportWeight hb
  have hWd : Differentiable ℝ (transportWeight b) := hW.differentiable (by simp)
  refine ⟨n * max C₂ 0, by positivity, fun h hh => ?_⟩
  have hk : ∀ k : Fin n,
      |∫ p, fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1)
          * h p * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        max C₂ 0 * (Real.sqrt (∫ p, h p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure))
          * (Real.sqrt (∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) := by
    intro k
    have hhk := memSM_positionPartial hh k
    have he : ‖(EuclideanSpace.single k (1 : ℝ) : Vec n)‖ = 1 := by simp
    have hmeas : Measurable fun p : Vec n × Vec n =>
        fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1) := by
      have heq : (fun p : Vec n × Vec n =>
          fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1)) =
          fun p => fderiv ℝ (transportWeight b) p (EuclideanSpace.single k 1, 0) :=
        funext fun p => fderiv_fiber_fst_apply (hWd p) _
      rw [heq]
      exact ((hW.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    have hP : ∀ p : Vec n × Vec n, |fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1
        (EuclideanSpace.single k 1)| ≤ CW * (1 + ‖p.2‖) ^ 2 := by
      intro p
      have h₁ := (fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1).le_opNorm
        (EuclideanSpace.single k 1)
      rw [he, mul_one, Real.norm_eq_abs] at h₁
      exact h₁.trans (hCW p.1 p.2)
    have hb2 := hC₂ _ hmeas hP h (positionPartial k h) hh hhk
    rw [toReal_eLpNorm_eq_sqrt_sq (memLp_of_memSM hh),
      toReal_eLpNorm_eq_sqrt (memLp_gradient_fiber_of_memSM hh),
      toReal_eLpNorm_eq_sqrt_sq (memLp_of_memSM hhk),
      toReal_eLpNorm_eq_sqrt (memLp_gradient_fiber_of_memSM hhk)] at hb2
    refine hb2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hX : ∀ k : Fin n, 0 ≤ ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure :=
    fun k => integral_nonneg fun p => sq_nonneg _
  have hY : ∀ k : Fin n,
      0 ≤ ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure :=
    fun k => integral_nonneg fun p => sq_nonneg _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [← Finset.mul_sum]
  have hc : 0 ≤ max C₂ 0 * (Real.sqrt (∫ p, h p ^ 2 ∂gaussianPhaseMeasure)
      + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure)) := by
    positivity
  exact (mul_le_mul_of_nonneg_left (sum_sqrt_add_sqrt_le hX hY) hc).trans_eq (by ring)

end StationaryKFP
