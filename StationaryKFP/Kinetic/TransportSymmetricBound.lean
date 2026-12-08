/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Approximation.TransportCompact
import StationaryKFP.Gaussian.PolynomialEstimates
import StationaryKFP.Kinetic.DifferentiatedEnergy
import StationaryKFP.Kinetic.PositionDerivative

/-!
# The symmetric transport part for the position derivatives

Step 2 of the proof of `lem:smooth-microscopic-x-regularity` in `main-ndim-projection.tex`
(commit `1f1676f`; graph node `lem:smooth-microscopic-x-regularity#transport-symmetric`,
`eq:x-transport-symmetric-bound`, l.2559–2574): for a smooth `ℤⁿ`-periodic flow `b` there is a
constant `C_b`, depending only on `n` and `b`, such that for every `h ∈ 𝒮_M`, with
`h_k = ∂_{x_k} h`,
`|Σ_k ⟨𝒯h_k, h_k⟩_𝓗| ≤ C_b (‖∇_x h‖²_𝓗 + ‖∇_y∇_x h‖²_𝓗)`.
Here `𝓗 = L²(M(y) dx dy)` (`gaussianPhaseMeasure`), `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k² M dx dy` and
`‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|² M dx dy`, as in the differentiated energy identity
`eq:x-differentiated-energy` (`inv_mul_sum_integral_norm_gradient_positionPartial_sq`).

The proof follows l.2560–2561. Each `h_k` lies in `𝒮_M` (`memSM_positionPartial`; the routine
claim of l.2135–2136 that `x`-differentiations on `𝒮_M` are classical). For `f ∈ 𝒮_M`:

- the symmetric part `eq:T-symmetric-part` of `lem:T-structure` (l.1196–1202,
  `integral_transportOperator_mul_self`) gives `⟨𝒯f, f⟩_𝓗 = ½ ∫ W f² M dx dy`. Its convergence
  premises hold on `𝒮_M`: `⟨𝒯f, f⟩_𝓗` converges by `integrable_transportOperator_mul_self`,
  and `|W f²| ≤ C (1 + |y|)² |f| · |f|` is a product of two functions in `𝓗`;
- the bound `|W| ≤ C_b (1 + |y|)²` of `eq:B-W-bounds` (l.1170–1180, with `α = 0`,
  `norm_iteratedFDeriv_transportWeight_le`) and the quadratic pairing bound
  `eq:gaussian-quadratic-pair` of `lem:gaussian-polynomial-estimates` (l.2228–2235 and
  l.2247–2261, `abs_integral_quadratic_pair_le`, with `P₂ = W` and `f = g`) give
  `|∫ W f² M| ≤ C (‖f‖_𝓗 + ‖∇_y f‖_𝓗)² ≤ 2 C (‖f‖²_𝓗 + ‖∇_y f‖²_𝓗)`.

The constant is fixed before `h`: it comes from the bound on `W` and the constant of the pairing
bound, so it depends only on `n` and `b`. Summing over `k` gives the estimate. Neither the
stationary equation nor `ε` enters, and `∇ₓ·b = 0` is not used.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## Square integrability on `𝒮_M` -/

/-- `‖u‖₂² = ∫ |u|²` for `u ∈ L²`. -/
private theorem toReal_eLpNorm_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {u : α → F} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal ^ 2 = ∫ a, ‖u a‖ ^ 2 ∂μ := by
  have hnn : 0 ≤ ∫ a, ‖u a‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun a => by positivity
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- The `y`-derivative of `f` at `p` is the Fréchet derivative of `f` in the `y`-directions. -/
private theorem fderiv_fiber_eq {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) :
    fderiv ℝ (fun y => f (p.1, y)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)) :=
  ((hf p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- `|∇_y f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun y => f (p.1, y)) p.2‖ ≤ ‖fderiv ℝ f p‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, fderiv_fiber_eq hf p]
  calc ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖
      ≤ ‖fderiv ℝ f p‖ * ‖ContinuousLinearMap.inr ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f p‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    _ = ‖fderiv ℝ f p‖ := mul_one _

private theorem continuous_gradient_fiber {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun y => f (p.1, y)) p.2 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fderiv_fiber_eq hd]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- `f ∈ 𝓗` for `f ∈ 𝒮_M`. -/
private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- `∇_y f ∈ 𝓗` for `f ∈ 𝒮_M`. -/
private theorem memLp_gradient_fiber_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp (fun p => ∇ (fun y => f (p.1, y)) p.2) 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 1
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at h
  refine h.of_le (continuous_gradient_fiber (hf.1.of_le (by simp))).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_norm]
  exact norm_gradient_fiber_le (hf.1.differentiable (by simp)) p

/-! ## The transport weight -/

private theorem continuous_transportWeight {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    Continuous (transportWeight b) :=
  continuous_snd.inner ((((contDiff_infty_iff_fderiv.1 hb).2).continuous.comp
    continuous_fst).clm_apply ((hb.continuous.comp continuous_fst).add continuous_snd))

/-- The bound `|W(x, y)| ≤ C_b (1 + |y|)²` of `eq:B-W-bounds` with `α = 0`. -/
private theorem exists_abs_transportWeight_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, ∀ p : Vec n × Vec n, |transportWeight b p| ≤ C * (1 + ‖p.2‖) ^ 2 := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 0
  refine ⟨C, fun p => ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC p.1 p.2

/-- `∫ W f² M dx dy` converges for `f ∈ 𝒮_M` and a smooth periodic `b`. -/
private theorem integrable_transportWeight_mul_sq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    Integrable (fun p => transportWeight b p * f p ^ 2) gaussianPhaseMeasure := by
  obtain ⟨hs, -, hL⟩ := hf
  obtain ⟨CW, hCW⟩ := exists_abs_transportWeight_le hb hb_per
  have h0 : MemLp (fun p => ‖f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 0
  have h20 : MemLp (fun p => (1 + ‖p.2‖) ^ 2 * ‖f p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 2 0
  refine ((h20.integrable_mul h0).const_mul CW).mono'
    ((continuous_transportWeight hb).mul (hs.continuous.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_pow]
  calc |transportWeight b p| * |f p| ^ 2 ≤ CW * (1 + ‖p.2‖) ^ 2 * |f p| ^ 2 := by
        gcongr
        exact hCW p
    _ = CW * ((1 + ‖p.2‖) ^ 2 * |f p| * |f p|) := by ring

/-! ## The symmetric transport part -/

/-- The estimate for one function: `|⟨𝒯f, f⟩_𝓗| ≤ C_b (‖f‖²_𝓗 + ‖∇_y f‖²_𝓗)` for every
`f ∈ 𝒮_M`, with `C_b` chosen before `f`. -/
private theorem exists_abs_integral_transportOperator_mul_self_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec n × Vec n → ℝ, MemSM f →
      |∫ p, transportOperator b f p * f p ∂gaussianPhaseMeasure| ≤
        C * (∫ p, f p ^ 2 ∂gaussianPhaseMeasure
          + ∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨CW, hCW⟩ := exists_abs_transportWeight_le hb hb_per
  obtain ⟨C, hC⟩ := abs_integral_quadratic_pair_le (n := n) CW
  refine ⟨max C 0, le_max_right _ _, fun f hf => ?_⟩
  have hpair := hC (transportWeight b) (continuous_transportWeight hb).measurable hCW f f hf hf
  have hsym := integral_transportOperator_mul_self hb hb_per hf.1 hf.2.1
    (integrable_transportOperator_mul_self hb hb_per hf)
    (integrable_transportWeight_mul_sq hb hb_per hf)
  set A := (eLpNorm f 2 gaussianPhaseMeasure).toReal with hA
  set B := (eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2 gaussianPhaseMeasure).toReal
    with hB
  have hA2 : A ^ 2 = ∫ p, f p ^ 2 ∂gaussianPhaseMeasure := by
    rw [hA, toReal_eLpNorm_sq (memLp_of_memSM hf)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hB2 : B ^ 2 = ∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure := by
    rw [hB, toReal_eLpNorm_sq (memLp_gradient_fiber_of_memSM hf)]
  have hWff : ∫ p, transportWeight b p * f p ^ 2 ∂gaussianPhaseMeasure =
      ∫ p, transportWeight b p * f p * f p ∂gaussianPhaseMeasure := by
    congr 1
    funext p
    ring
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have h₁ : |∫ p, transportWeight b p * f p * f p ∂gaussianPhaseMeasure| ≤
      max C 0 * ((A + B) * (A + B)) :=
    hpair.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h₂ : (A + B) * (A + B) ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
  rw [hsym, hWff, ← hA2, ← hB2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |∫ p, transportWeight b p * f p * f p ∂gaussianPhaseMeasure|
      ≤ 1 / 2 * (max C 0 * ((A + B) * (A + B))) := by gcongr
    _ ≤ 1 / 2 * (max C 0 * (2 * (A ^ 2 + B ^ 2))) := by gcongr
    _ = max C 0 * (A ^ 2 + B ^ 2) := by ring

/-- **The symmetric transport part for the position derivatives** `eq:x-transport-symmetric-bound`
(graph node `lem:smooth-microscopic-x-regularity#transport-symmetric`, Step 2 of the proof of
`lem:smooth-microscopic-x-regularity`, l.2559–2574 of `main-ndim-projection.tex`): for a smooth
`ℤⁿ`-periodic `b` there is a constant `C_b ≥ 0`, depending only on `n` and `b`, such that for
every `h ∈ 𝒮_M`, with `h_k = ∂_{x_k} h`,
`|Σ_k ⟨𝒯h_k, h_k⟩_𝓗| ≤ C_b (‖∇_x h‖²_𝓗 + ‖∇_y∇_x h‖²_𝓗)`, where
`‖∇_x h‖²_𝓗 = Σ_k ∫ h_k² M dx dy` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|² M dx dy`. -/
theorem abs_sum_integral_transportOperator_positionPartial_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∑ k, ∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
          ∂gaussianPhaseMeasure| ≤
        C * (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
          + ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
              ∂gaussianPhaseMeasure) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_transportOperator_mul_self_le hb hb_per
  refine ⟨C, hC0, fun h hh => ?_⟩
  calc |∑ k, ∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
          ∂gaussianPhaseMeasure|
      ≤ ∑ k, |∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
          ∂gaussianPhaseMeasure| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, C * (∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
          + ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
              ∂gaussianPhaseMeasure) :=
        Finset.sum_le_sum fun k _ => hC _ (memSM_positionPartial hh k)
    _ = C * (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
          + ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
              ∂gaussianPhaseMeasure) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]

end StationaryKFP
