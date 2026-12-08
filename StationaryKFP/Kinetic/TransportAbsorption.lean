/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.ProjectionSplit
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Gaussian.PolynomialEstimates
import StationaryKFP.Kinetic.GaussianPoincare
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SymmetricTransport

/-!
# Absorption of the transport form

The step "Closing the microscopic estimate" of the proof of `lem:basic-stationary-macro-micro` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:basic-stationary-macro-micro#transport-absorption`, l.2410–2445). For `h ∈ 𝒮_M`, split as
`q = Π h` and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125). In Lean, `q` is
`fun p => maxwellianProjection h p.1` and `r` is `fun p => h p - maxwellianProjection h p.1`. Let
`W = y·(D_x b)(b + y)` be the transport weight of `eq:B-W-def` (l.1120–1124).

- `abs_integral_transportWeight_mul_maxwellianProjection_mul_le` (l.2414–2423, introduced at
  l.2411–2413): `|∫ W q r M dx dy| ≤ C_b ‖q‖_{L²} (‖r‖_𝓗 + ‖∇_y r‖_𝓗)`;
- `abs_integral_transportWeight_mul_sub_maxwellianProjection_sq_le` (l.2424–2434):
  `|∫ W r² M dx dy| ≤ C_b (‖r‖_𝓗 + ‖∇_y r‖_𝓗)²`;
- `sqrt_integral_sub_maxwellianProjection_sq_le` (l.2435–2436): `‖r‖_𝓗 ≤ ‖∇_y r‖_𝓗`;
- `abs_integral_transportOperator_mul_self_le` (l.2437–2445): there are `C_b ≥ 0` and `ε_b > 0`,
  depending only on `n` and `b`, with `|⟨𝒯h, h⟩_𝓗| ≤ (4ε)⁻¹ ‖∇_y r‖²_𝓗 + C_b ε ‖q‖²_{L²}` for
  `0 < ε ≤ ε_b` and every `h ∈ 𝒮_M`.

The two weighted bounds are the quadratic pairing bound `eq:gaussian-quadratic-pair` of
`lem:gaussian-polynomial-estimates` (`abs_integral_quadratic_pair_le`) with `P₂ = W`, "one factor
of the quadratic weight on each side" (l.2412–2413), for `(f, g) = (q, r)` and `(r, r)`. Its
growth premise `|W| ≤ C_b (1 + |y|)²` is `eq:B-W-bounds` with `α = 0`
(`norm_iteratedFDeriv_transportWeight_le`). Both `q` and `r` lie in `𝒮_M`
(`MemSM.maxwellianProjection_fst`, `MemSM.sub_maxwellianProjection_fst`); for `q` this is the
implicit premise that every polynomial moment of `M` is finite (graph node
`ext:gaussian-moments`). For `f = q`, `∇_y q = 0`, and `‖q‖_𝓗 = ‖q‖_{L²}` because `M(y) dy` is
a probability measure (`integral_fun_fst_gaussianPhaseMeasure`). The Poincaré bound is
`eq:gaussian-poincare` (`sqrt_integral_sq_le_sqrt_integral_norm_gradient_sq`) for `r`, with
`Π r = 0` (`maxwellianProjection_sub_maxwellianProjection`, from graph node
`sec:approximation#Pi-orthogonal`).

For the last bound, `eq:T-h-qr-r2` (`integral_transportOperator_mul_self_eq_split`) gives
`⟨𝒯h, h⟩_𝓗 = ∫ W q r M + ½ ∫ W r² M`. With `‖r‖_𝓗 ≤ ‖∇_y r‖_𝓗`, the first two bounds give
`|∫ W q r M| ≤ 2 C₁ ‖q‖_{L²} ‖∇_y r‖_𝓗 ≤ (8ε)⁻¹ ‖∇_y r‖²_𝓗 + 8 C₁² ε ‖q‖²_{L²}` (Young's
inequality) and `½ |∫ W r² M| ≤ 2 C₂ ‖∇_y r‖²_𝓗 ≤ (8ε)⁻¹ ‖∇_y r‖²_𝓗` once `16 C₂ ε ≤ 1`. So
`C_b = 8 C₁²` and `ε_b = (16 C₂ + 1)⁻¹`. They depend only on `n` and `b`, and they are chosen
before `ε` and `h`, as the convention of l.641–643 requires. The step uses neither the stationary
equation nor `R`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## `L²` norms as square roots -/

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

/-! ## Consequences of `f ∈ 𝒮_M` -/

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
        exact ContinuousLinearMap.norm_inr_le_one ℝ (Vec n) (Vec n)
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

/-! ## The weighted pairing with `W` -/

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

/-- `eq:gaussian-quadratic-pair` with `P₂ = W`, with a nonnegative constant chosen before `f` and
`g` and the norms written as square roots of integrals:
`|∫ W f g M dx dy| ≤ C_b (‖f‖_𝓗 + ‖∇_y f‖_𝓗)(‖g‖_𝓗 + ‖∇_y g‖_𝓗)` for all `f, g ∈ 𝒮_M`. -/
private theorem exists_abs_integral_transportWeight_mul_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Vec n × Vec n → ℝ, MemSM f → MemSM g →
      |∫ p, transportWeight b p * f p * g p ∂gaussianPhaseMeasure| ≤
        C * ((Real.sqrt (∫ p, f p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure))
          * (Real.sqrt (∫ p, g p ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => g (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure))) := by
  obtain ⟨CW, hCW⟩ := exists_abs_transportWeight_le hb hb_per
  obtain ⟨C, hC⟩ := abs_integral_quadratic_pair_le (n := n) CW
  refine ⟨max C 0, le_max_right _ _, fun f g hf hg => ?_⟩
  have hpair := hC (transportWeight b) (continuous_transportWeight hb).measurable hCW f g hf hg
  rw [toReal_eLpNorm_eq_sqrt_sq (memLp_of_memSM hf), toReal_eLpNorm_eq_sqrt_sq (memLp_of_memSM hg),
    toReal_eLpNorm_eq_sqrt (memLp_gradient_fiber_of_memSM hf),
    toReal_eLpNorm_eq_sqrt (memLp_gradient_fiber_of_memSM hg)] at hpair
  exact hpair.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ## The three bounds of the step -/

/-- **The cross term** (graph node `lem:basic-stationary-macro-micro#transport-absorption`, its
first bound: the display at l.2414–2423 of `main-ndim-projection.tex`, introduced at
l.2411–2413): for a smooth `ℤⁿ`-periodic `b` there is `C_b ≥ 0`, depending only on `n` and `b`,
such that `|∫ W q r M dx dy| ≤ C_b ‖q‖_{L²} (‖r‖_𝓗 + ‖∇_y r‖_𝓗)` for every `h ∈ 𝒮_M`, where
`q = Π h` and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125) and `W` is the transport weight of
`eq:B-W-def`. It is `eq:gaussian-quadratic-pair` with `P₂ = W`, `f = q` and `g = r`; here
`∇_y q = 0` and `‖q‖_𝓗 = ‖q‖_{L²}`. -/
theorem abs_integral_transportWeight_mul_maxwellianProjection_mul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∫ p, transportWeight b p * maxwellianProjection h p.1
          * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure| ≤
        C * Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)
          * (Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_transportWeight_mul_mul_le hb hb_per
  refine ⟨C, hC0, fun h hh => ?_⟩
  have hpair := hC _ _ hh.maxwellianProjection_fst hh.sub_maxwellianProjection_fst
  -- `∇_y q = 0` and `‖q‖_𝓗 = ‖q‖_{L²}`.
  have hq0 : ∫ p : Vec n × Vec n, ‖∇ (fun _ : Vec n => maxwellianProjection h p.1) p.2‖ ^ 2
      ∂gaussianPhaseMeasure = 0 := by
    simp
  have hq2 : ∫ p : Vec n × Vec n, maxwellianProjection h p.1 ^ 2 ∂gaussianPhaseMeasure =
      ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume :=
    integral_fun_fst_gaussianPhaseMeasure fun x => maxwellianProjection h x ^ 2
  simp only [hq0, hq2, Real.sqrt_zero, add_zero] at hpair
  calc _ ≤ _ := hpair
    _ = _ := by ring

/-- **The `r²` term** (graph node `lem:basic-stationary-macro-micro#transport-absorption`, its
second bound: the display at l.2424–2434 of `main-ndim-projection.tex`): for a smooth
`ℤⁿ`-periodic `b` there is `C_b ≥ 0`, depending only on `n` and `b`, such that
`|∫ W r² M dx dy| ≤ C_b (‖r‖_𝓗 + ‖∇_y r‖_𝓗)²` for every `h ∈ 𝒮_M`, where `r = (I − Π) h`
(`eq:flux-defect`, l.2117–2125) and `W` is the transport weight of `eq:B-W-def`. It is
`eq:gaussian-quadratic-pair` with `P₂ = W` and `f = g = r`. -/
theorem abs_integral_transportWeight_mul_sub_maxwellianProjection_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec n × Vec n → ℝ, MemSM h →
      |∫ p, transportWeight b p * (h p - maxwellianProjection h p.1) ^ 2
          ∂gaussianPhaseMeasure| ≤
        C * (Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)
            + Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_transportWeight_mul_mul_le hb hb_per
  refine ⟨C, hC0, fun h hh => ?_⟩
  have hr := hh.sub_maxwellianProjection_fst
  have hsq : ∫ p, transportWeight b p * (h p - maxwellianProjection h p.1) ^ 2
      ∂gaussianPhaseMeasure =
      ∫ p, transportWeight b p * (h p - maxwellianProjection h p.1)
        * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure := by
    congr 1
    funext p
    ring
  rw [hsq, sq]
  exact hC _ _ hr hr

/-- **The Poincaré bound for `r`** (graph node
`lem:basic-stationary-macro-micro#transport-absorption`, its third bound; l.2435–2436 of
`main-ndim-projection.tex`): `‖r‖_𝓗 ≤ ‖∇_y r‖_𝓗` for every `h ∈ 𝒮_M`, where `r = (I − Π) h`
(`eq:flux-defect`, l.2117–2125). It is `eq:gaussian-poincare` (l.2205–2212) for `r ∈ 𝒮_M`,
since `Π r = 0`. -/
theorem sqrt_integral_sub_maxwellianProjection_sq_le {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
      Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
        ∂gaussianPhaseMeasure) :=
  sqrt_integral_sq_le_sqrt_integral_norm_gradient_sq hh.sub_maxwellianProjection_fst
    (Eventually.of_forall (maxwellianProjection_sub_maxwellianProjection h))

/-! ## The absorption -/

/-- The arithmetic of the absorption: from `|I₁| ≤ C₁ a (s + g)`, `|I₂| ≤ C₂ (s + g)²` and
`s ≤ g`, Young's inequality and `16 C₂ ε ≤ 1` give
`|I₁ + ½ I₂| ≤ (4ε)⁻¹ g² + 8 C₁² ε a²`. -/
private theorem abs_add_half_mul_le {I₁ I₂ a s g C₁ C₂ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hsg : s ≤ g) (hε : 0 < ε) (hεb : ε ≤ (16 * C₂ + 1)⁻¹)
    (h₁ : |I₁| ≤ C₁ * a * (s + g)) (h₂ : |I₂| ≤ C₂ * (s + g) ^ 2) :
    |I₁ + 1 / 2 * I₂| ≤ (4 * ε)⁻¹ * g ^ 2 + 8 * C₁ ^ 2 * ε * a ^ 2 := by
  have hg : 0 ≤ g := hs.trans hsg
  -- The cross term: `|I₁| ≤ 2 C₁ a g`.
  have hI₁ : |I₁| ≤ 2 * C₁ * a * g := by
    calc |I₁| ≤ C₁ * a * (s + g) := h₁
      _ ≤ C₁ * a * (g + g) := by gcongr
      _ = 2 * C₁ * a * g := by ring
  -- The `r²` term: `|I₂| ≤ 4 C₂ g²`.
  have hI₂ : |I₂| ≤ 4 * C₂ * g ^ 2 := by
    calc |I₂| ≤ C₂ * (s + g) ^ 2 := h₂
      _ ≤ C₂ * (g + g) ^ 2 := by gcongr
      _ = 4 * C₂ * g ^ 2 := by ring
  -- Young's inequality: `2 C₁ a g ≤ (8ε)⁻¹ g² + 8 C₁² ε a²`.
  have hYoung : 2 * C₁ * a * g ≤ (8 * ε)⁻¹ * g ^ 2 + 8 * C₁ ^ 2 * ε * a ^ 2 := by
    have key : (8 * ε)⁻¹ * g ^ 2 + 8 * C₁ ^ 2 * ε * a ^ 2 - 2 * C₁ * a * g =
        (8 * ε)⁻¹ * (g - 8 * ε * C₁ * a) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ (8 * ε)⁻¹ * (g - 8 * ε * C₁ * a) ^ 2 := by positivity
    linarith
  -- The choice of `ε_b`: `2 C₂ g² ≤ (8ε)⁻¹ g²`, since `16 C₂ ε ≤ 1`.
  have hε16 : 16 * C₂ * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hεb (by positivity : (0 : ℝ) ≤ 16 * C₂ + 1)
    rw [mul_inv_cancel₀ (by positivity)] at h
    linarith [show (16 * C₂ + 1) * ε = 16 * C₂ * ε + ε by ring]
  have hsmall : 2 * C₂ * g ^ 2 ≤ (8 * ε)⁻¹ * g ^ 2 := by
    have key : (8 * ε)⁻¹ * g ^ 2 - 2 * C₂ * g ^ 2 = (8 * ε)⁻¹ * g ^ 2 * (1 - 16 * C₂ * ε) := by
      field_simp
      ring
    have : 0 ≤ (8 * ε)⁻¹ * g ^ 2 * (1 - 16 * C₂ * ε) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hsum : (8 * ε)⁻¹ + (8 * ε)⁻¹ = (4 * ε)⁻¹ := by
    field_simp
    ring
  calc |I₁ + 1 / 2 * I₂| ≤ |I₁| + |1 / 2 * I₂| := abs_add_le _ _
    _ = |I₁| + 1 / 2 * |I₂| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ 2 * C₁ * a * g + 1 / 2 * (4 * C₂ * g ^ 2) := by gcongr
    _ = 2 * C₁ * a * g + 2 * C₂ * g ^ 2 := by ring
    _ ≤ ((8 * ε)⁻¹ * g ^ 2 + 8 * C₁ ^ 2 * ε * a ^ 2) + (8 * ε)⁻¹ * g ^ 2 := by linarith
    _ = ((8 * ε)⁻¹ + (8 * ε)⁻¹) * g ^ 2 + 8 * C₁ ^ 2 * ε * a ^ 2 := by ring
    _ = (4 * ε)⁻¹ * g ^ 2 + 8 * C₁ ^ 2 * ε * a ^ 2 := by rw [hsum]

/-- **The transport form is absorbed by the dissipation** (graph node
`lem:basic-stationary-macro-micro#transport-absorption`, its last bound; l.2437–2445 of
`main-ndim-projection.tex`, with the two weighted bounds of l.2414–2434 and the Poincaré bound of
l.2435–2436): for a smooth, `ℤⁿ`-periodic, incompressible `b` there are `C_b ≥ 0` and `ε_b > 0`,
depending only on `n` and `b` (l.641–643), such that for `0 < ε ≤ ε_b` and every `h ∈ 𝒮_M`,
`|⟨𝒯h, h⟩_𝓗| ≤ (4ε)⁻¹ ‖∇_y r‖²_𝓗 + C_b ε ‖q‖²_{L²}`, where `q = Π h` and `r = (I − Π) h`
(`eq:flux-defect`, l.2117–2125). It combines `eq:T-h-qr-r2`, `⟨𝒯h, h⟩_𝓗 = ∫ W q r M + ½ ∫ W r² M`,
with the three bounds above and Young's inequality. -/
theorem abs_integral_transportOperator_mul_self_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εb : ℝ, 0 < εb ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h : Vec n × Vec n → ℝ, MemSM h →
        |∫ p, transportOperator b h p * h p ∂gaussianPhaseMeasure| ≤
          (4 * ε)⁻¹ * ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
              ∂gaussianPhaseMeasure
            + C * ε * ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_integral_transportWeight_mul_maxwellianProjection_mul_le hb hb_per
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    abs_integral_transportWeight_mul_sub_maxwellianProjection_sq_le hb hb_per
  refine ⟨8 * C₁ ^ 2, by positivity, (16 * C₂ + 1)⁻¹, by positivity,
    fun ε hε hεb h hh => ?_⟩
  have hQ : 0 ≤ ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  have hG : 0 ≤ ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
      ∂gaussianPhaseMeasure :=
    integral_nonneg fun p => sq_nonneg _
  have key := abs_add_half_mul_le hC₁0 hC₂0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (sqrt_integral_sub_maxwellianProjection_sq_le hh) hε hεb (hC₁ h hh) (hC₂ h hh)
  rw [Real.sq_sqrt hQ, Real.sq_sqrt hG] at key
  rw [integral_transportOperator_mul_self_eq_split hb hb_per hb_div hh]
  exact key

end StationaryKFP
