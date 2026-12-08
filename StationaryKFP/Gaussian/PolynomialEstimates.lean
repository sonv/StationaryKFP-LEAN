/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import StationaryKFP.Gaussian.Basic

/-!
# Gaussian polynomial estimates on `𝒮_M`

The estimates of graph node `lem:gaussian-polynomial-estimates` (statement l.2215–2262 of
`main-ndim-projection.tex`, commit `1f1676f`; proof l.2264–2291) for the class `𝒮_M` of graph
node `def:SM` (l.1592–1597, `MemSM`) in the Hilbert space `𝓗 = L²(M(y) dx dy)`
(`gaussianPhaseMeasure`):

- `eLpNorm_one_add_norm_mul_le`, the one-weight bound `eq:gaussian-one-weight` (l.2217–2227):
  `‖(1 + |y|) f‖_𝓗 ≤ C (‖f‖_𝓗 + ‖∇_y f‖_𝓗)`;
- `abs_integral_linear_pair_le`, the linear pairing bound `eq:gaussian-linear-pair`
  (l.2228–2246): `|∫ P₁ f g M dx dy| ≤ C ‖f‖_𝓗 (‖g‖_𝓗 + ‖∇_y g‖_𝓗)` when `|P₁| ≤ K (1 + |y|)`;
- `abs_integral_quadratic_pair_le`, the quadratic pairing bound `eq:gaussian-quadratic-pair`
  (l.2228–2235 and l.2247–2261):
  `|∫ P₂ f g M dx dy| ≤ C (‖f‖_𝓗 + ‖∇_y f‖_𝓗)(‖g‖_𝓗 + ‖∇_y g‖_𝓗)` when `|P₂| ≤ K (1 + |y|)²`.

The proof follows l.2265–2290. Gaussian integration by parts in `y_i` (graph node
`ext:gaussian-ibp`, `∫ ∂_{y_i}F M = ∫ y_i F M` with `F = y_i f²`) gives
`∫ y_i² f² M = ∫ f² M + 2 ∫ y_i f ∂_{y_i} f M`. It is applied on the whole phase space to the line
derivative in the direction `(0, e_i)`, so no slicing in `x` is needed: the cutoff `1_{(0,1)ⁿ}(x)`
is constant along these lines. Summing over `i` and using Cauchy–Schwarz gives
`X² ≤ n A² + 2 X B` for `X = ‖|y| f‖_𝓗`, `A = ‖f‖_𝓗`, `B = ‖∇_y f‖_𝓗`, hence `X ≤ n A + 2 B`.
The constant of `eq:gaussian-one-weight` is `n + 2`, and the pairing constants are `K (n + 2)`
and `K (n + 2)²`. The source states the pairing bounds for smooth `y`-polynomials `P₁` and `P₂`,
but its proof (l.2287–2290) uses only their growth bounds. The Lean statements assume only that
the weight `P` is measurable and satisfies the growth bound.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## `L²` norms as real numbers -/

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

/-! ## The Gaussian measure as a density on the whole phase space -/

/-- The open unit cube is measurable. -/
private theorem measurableSet_unitCube : MeasurableSet (unitCube : Set (Vec n)) := by
  have h : (unitCube : Set (Vec n)) = WithLp.ofLp ⁻¹' Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [h]
  exact (WithLp.measurable_ofLp 2 _) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

/-- The cutoff `1_{(0,1)ⁿ}`. -/
private noncomputable def cubeInd (x : Vec n) : ℝ := unitCube.indicator (fun _ => (1 : ℝ)) x

private theorem measurable_density :
    Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
  (contDiff_maxwellian.continuous.measurable.comp measurable_snd).ennreal_ofReal

private theorem indicator_density_eq (g : Vec n × Vec n → ℝ) (p : Vec n × Vec n) :
    (unitCube ×ˢ univ).indicator (fun p => (ENNReal.ofReal (maxwellian p.2)).toReal • g p) p =
      cubeInd p.1 * g p * maxwellian p.2 := by
  by_cases h : p.1 ∈ unitCube <;>
    simp [cubeInd, h, ENNReal.toReal_ofReal (maxwellian_pos p.2).le, mul_comm]

/-- `∫ g M(y) dx dy` over `𝕋ⁿ × ℝⁿ` is the Lebesgue integral of `1_{(0,1)ⁿ}(x) g(x, y) M(y)`. -/
private theorem integral_gaussianPhaseMeasure_eq (g : Vec n × Vec n → ℝ) :
    ∫ p, g p ∂gaussianPhaseMeasure = ∫ p, cubeInd p.1 * g p * maxwellian p.2 := by
  rw [gaussianPhaseMeasure, integral_withDensity_eq_integral_toReal_smul measurable_density
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), phaseVolume,
    ← integral_indicator (measurableSet_unitCube.prod MeasurableSet.univ)]
  simp only [indicator_density_eq]

private theorem integrable_volume_of_integrable {g : Vec n × Vec n → ℝ}
    (hg : Integrable g gaussianPhaseMeasure) :
    Integrable (fun p => cubeInd p.1 * g p * maxwellian p.2) := by
  rw [gaussianPhaseMeasure, integrable_withDensity_iff_integrable_smul' measurable_density
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg
  have h := (integrable_indicator_iff (measurableSet_unitCube.prod MeasurableSet.univ)).2 hg
  rwa [show (fun p => cubeInd p.1 * g p * maxwellian p.2) = _ from
    funext fun p => (indicator_density_eq g p).symm]

/-! ## Gaussian integration by parts in one velocity coordinate -/

/-- The components of the gradient are the partial derivatives. -/
private theorem gradient_apply_eq_fderiv (g : Vec n → ℝ) (y : Vec n) (i : Fin n) :
    (∇ g y) i = fderiv ℝ g y (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private theorem inner_eq_sum_mul (u v : Vec n) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem add_smul_eq (x y e : Vec n) (t : ℝ) :
    (x, y) + t • ((0 : Vec n), e) = (x, y + t • e) := by
  simp

/-- Gaussian integration by parts in `y_i` over `𝕋ⁿ × ℝⁿ` (l.2266–2275):
`∫ y_i² f² M dx dy = ∫ (f² + 2 y_i f ∂_{y_i} f) M dx dy`, applied to `F = y_i f²`. -/
private theorem integral_coord_sq_mul_sq {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (i : Fin n)
    (h₁ : Integrable (fun p => f p ^ 2 + 2 * p.2 i * f p * (∇ (fun y => f (p.1, y)) p.2) i)
      gaussianPhaseMeasure)
    (h₂ : Integrable (fun p => p.2 i ^ 2 * f p ^ 2) gaussianPhaseMeasure)
    (h₃ : Integrable (fun p => p.2 i * f p ^ 2) gaussianPhaseMeasure) :
    ∫ p, p.2 i ^ 2 * f p ^ 2 ∂gaussianPhaseMeasure =
      ∫ p, (f p ^ 2 + 2 * p.2 i * f p * (∇ (fun y => f (p.1, y)) p.2) i)
        ∂gaussianPhaseMeasure := by
  have : (volume : Measure (Vec n × Vec n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set e : Vec n := EuclideanSpace.single i 1 with he
  have hF : ∀ p : Vec n × Vec n, HasLineDerivAt ℝ (fun p => cubeInd p.1 * (p.2 i * f p ^ 2))
      (cubeInd p.1 * (f p ^ 2 + 2 * p.2 i * f p * (∇ (fun y => f (p.1, y)) p.2) i)) p
      ((0 : Vec n), e) := by
    rintro ⟨x, y⟩
    have hφ : DifferentiableAt ℝ (fun y' => f (x, y')) y :=
      (hf (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)
    have h1 : HasDerivAt (fun t : ℝ => (y + t • e) i) 1 0 := by
      have h := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).hasFDerivAt.hasLineDerivAt (x := y) e
      simpa [HasLineDerivAt, he] using h
    have h2 : HasDerivAt (fun t : ℝ => f (x, y + t • e))
        (fderiv ℝ (fun y' => f (x, y')) y e) 0 := hφ.hasFDerivAt.hasLineDerivAt e
    have h3 := (h1.mul (h2.pow 2)).const_mul (cubeInd x)
    unfold HasLineDerivAt
    simp only [add_smul_eq]
    convert h3 using 1
    congr 1
    simp [gradient_apply_eq_fderiv, he]
    ring
  have hG : ∀ p : Vec n × Vec n, HasLineDerivAt ℝ (fun p : Vec n × Vec n => maxwellian p.2)
      (-(p.2 i * maxwellian p.2)) p ((0 : Vec n), e) := by
    rintro ⟨x, y⟩
    have h := (hasFDerivAt_maxwellian y).hasLineDerivAt e
    unfold HasLineDerivAt at h ⊢
    simp only [add_smul_eq]
    convert h using 1
    simp [he, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    ring
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Vec n × Vec n))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun p => cubeInd p.1 * (p.2 i * f p ^ 2))
    (f' := fun p => cubeInd p.1 * (f p ^ 2 + 2 * p.2 i * f p * (∇ (fun y => f (p.1, y)) p.2) i))
    (g := fun p => maxwellian p.2) (g' := fun p => -(p.2 i * maxwellian p.2))
    ?_ ?_ ?_ (fun p _ => hF p) (fun p _ => hG p)
  · simp only [ContinuousLinearMap.mul_apply'] at key
    rw [integral_gaussianPhaseMeasure_eq, integral_gaussianPhaseMeasure_eq, ← neg_inj, ← key,
      ← integral_neg]
    congr 1
    funext p
    ring
  · simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using
      integrable_volume_of_integrable h₁
  · have h := (integrable_volume_of_integrable h₂).neg
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [ContinuousLinearMap.mul_apply', Pi.neg_apply]
    ring
  · simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using
      integrable_volume_of_integrable h₃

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
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    _ = ‖fderiv ℝ f p‖ := mul_one _

private theorem continuous_gradient_fiber {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun y => f (p.1, y)) p.2 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fderiv_fiber_eq hd]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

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
  refine h.of_le (continuous_gradient_fiber (hf.1.of_le (by simp))).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_norm]
  exact norm_gradient_fiber_le (hf.1.differentiable (by simp)) p

/-! ## The one-weight estimate -/

/-- `X² ≤ a² + 2 X B` forces `X ≤ a + 2 B` for nonnegative `a` and `B`. -/
private theorem le_add_two_mul_of_sq_le {X a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h : X ^ 2 ≤ a ^ 2 + 2 * X * B) : X ≤ a + 2 * B := by
  nlinarith

/-- `eq:gaussian-one-weight` with the explicit constant `n + 2`, in real form. -/
private theorem toReal_eLpNorm_one_add_norm_mul_le {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    (eLpNorm (fun p => (1 + ‖p.2‖) * f p) 2 gaussianPhaseMeasure).toReal ≤
      (n + 2) * ((eLpNorm f 2 gaussianPhaseMeasure).toReal +
        (eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2 gaussianPhaseMeasure).toReal) := by
  set μ : Measure (Vec n × Vec n) := gaussianPhaseMeasure
  set G : Vec n × Vec n → Vec n := fun p => ∇ (fun y => f (p.1, y)) p.2
  have hc : Continuous f := hf.1.continuous
  have hd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have hGc : Continuous G := continuous_gradient_fiber (hf.1.of_le (by simp))
  have hfL : MemLp f 2 μ := memLp_of_memSM hf
  have hwL : MemLp (fun p => (1 + ‖p.2‖) * f p) 2 μ := memLp_one_add_norm_mul_of_memSM hf
  have hGL : MemLp G 2 μ := memLp_gradient_fiber_of_memSM hf
  have hyc : ∀ i : Fin n, Continuous fun p : Vec n × Vec n => p.2 i := fun i =>
    (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp continuous_snd
  have huL : MemLp (fun p => ‖p.2‖ * f p) 2 μ :=
    hwL.of_le ((continuous_norm.comp continuous_snd).mul hc).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_norm,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖p.2‖)]
        gcongr
        linarith)
  have hyiL : ∀ i : Fin n, MemLp (fun p => p.2 i * f p) 2 μ := fun i =>
    huL.of_le ((hyc i).mul hc).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_norm]
        gcongr
        exact PiLp.norm_apply_le p.2 i)
  have hGiL : ∀ i : Fin n, MemLp (fun p => (G p) i) 2 μ := fun i =>
    hGL.of_le ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp hGc).aestronglyMeasurable
      (Eventually.of_forall fun p => PiLp.norm_apply_le (G p) i)
  have hf2 : Integrable (fun p => f p ^ 2) μ := hfL.integrable_sq
  have hI2 : ∀ i : Fin n, Integrable (fun p => p.2 i ^ 2 * f p ^ 2) μ := fun i => by
    simpa only [mul_pow] using (hyiL i).integrable_sq
  have hI3 : ∀ i : Fin n, Integrable (fun p => p.2 i * f p ^ 2) μ := fun i => by
    have h : Integrable (fun p => p.2 i * f p * f p) μ := (hyiL i).integrable_mul hfL
    simpa only [mul_assoc, ← sq] using h
  have hI1 : ∀ i : Fin n, Integrable (fun p => f p ^ 2 + 2 * p.2 i * f p * (G p) i) μ :=
    fun i => by
      have h : Integrable (fun p => p.2 i * f p * (G p) i) μ := (hyiL i).integrable_mul (hGiL i)
      refine (hf2.add (h.const_mul 2)).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply]
      ring
  have hpt : ∀ p, |f p * ⟪p.2, G p⟫| ≤ ‖‖p.2‖ * f p‖ * ‖G p‖ := fun p => by
    rw [abs_mul, norm_mul, norm_norm, Real.norm_eq_abs]
    calc |f p| * |⟪p.2, G p⟫| ≤ |f p| * (‖p.2‖ * ‖G p‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = ‖p.2‖ * |f p| * ‖G p‖ := by ring
  have hbd : Integrable (fun p => ‖‖p.2‖ * f p‖ * ‖G p‖) μ := huL.norm.integrable_mul hGL.norm
  have hIin : Integrable (fun p => f p * ⟪p.2, G p⟫) μ :=
    hbd.mono' (hc.mul (continuous_snd.inner hGc)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact hpt p)
  -- The integrated identity `∫ |y|² f² = n ∫ f² + 2 ∫ f y·∇_y f`.
  have hid : ∀ i : Fin n, ∫ p, p.2 i ^ 2 * f p ^ 2 ∂μ =
      ∫ p, (f p ^ 2 + 2 * p.2 i * f p * (G p) i) ∂μ :=
    fun i => integral_coord_sq_mul_sq hd i (hI1 i) (hI2 i) (hI3 i)
  have hsum : ∫ p, ‖p.2‖ ^ 2 * f p ^ 2 ∂μ =
      n * ∫ p, f p ^ 2 ∂μ + 2 * ∫ p, f p * ⟪p.2, G p⟫ ∂μ := by
    have e1 : (fun p : Vec n × Vec n => ‖p.2‖ ^ 2 * f p ^ 2) =
        fun p => ∑ i, p.2 i ^ 2 * f p ^ 2 := by
      funext p
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    have e2 : (fun p : Vec n × Vec n => ∑ i, (f p ^ 2 + 2 * p.2 i * f p * (G p) i)) =
        fun p => n * f p ^ 2 + 2 * (f p * ⟪p.2, G p⟫) := by
      funext p
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inner_eq_sum_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, integral_finsetSum _ fun i _ => hI2 i, Finset.sum_congr rfl fun i _ => hid i,
      ← integral_finsetSum _ fun i _ => hI1 i, e2,
      integral_add (hf2.const_mul _) (hIin.const_mul _), integral_const_mul, integral_const_mul]
  -- Cauchy–Schwarz and the quadratic inequality.
  set A := (eLpNorm f 2 μ).toReal with hA
  set B := (eLpNorm G 2 μ).toReal
  set X := (eLpNorm (fun p => ‖p.2‖ * f p) 2 μ).toReal with hX
  have hA2 : A ^ 2 = ∫ p, f p ^ 2 ∂μ := by
    rw [hA, toReal_eLpNorm_sq hfL]
    simp [Real.norm_eq_abs, sq_abs]
  have hX2 : X ^ 2 = ∫ p, ‖p.2‖ ^ 2 * f p ^ 2 ∂μ := by
    rw [hX, toReal_eLpNorm_sq huL]
    congr 1
    funext p
    rw [norm_mul, norm_norm, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcross : ∫ p, f p * ⟪p.2, G p⟫ ∂μ ≤ X * B :=
    calc ∫ p, f p * ⟪p.2, G p⟫ ∂μ ≤ ∫ p, ‖‖p.2‖ * f p‖ * ‖G p‖ ∂μ :=
          integral_mono hIin hbd fun p => (le_abs_self _).trans (hpt p)
      _ ≤ X * B := integral_norm_mul_norm_le huL hGL
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hquad : X ^ 2 ≤ (n * A) ^ 2 + 2 * X * B := by
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    rw [hX2, hsum, ← hA2]
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg A)]
  have hXle : X ≤ n * A + 2 * B :=
    le_add_two_mul_of_sq_le (by positivity) hB0 hquad
  have htri : (eLpNorm (fun p => (1 + ‖p.2‖) * f p) 2 μ).toReal ≤ A + X := by
    have h : (fun p => (1 + ‖p.2‖) * f p) = f + fun p => ‖p.2‖ * f p := by
      funext p
      simp only [Pi.add_apply]
      ring
    rw [h, hA, hX, ← ENNReal.toReal_add hfL.eLpNorm_ne_top huL.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfL.eLpNorm_ne_top, huL.eLpNorm_ne_top⟩)
      (eLpNorm_add_le one_le_two)
  nlinarith [mul_nonneg hn0 hB0]

/-! ## The estimates of `lem:gaussian-polynomial-estimates` -/

/-- **The one-weight Gaussian estimate** `eq:gaussian-one-weight` (graph node
`lem:gaussian-polynomial-estimates`, l.2217–2227 of `main-ndim-projection.tex`; proof
l.2265–2286): there is a constant `C`, depending only on `n` (one can take `C = n + 2`), with
`‖(1 + |y|) f‖_𝓗 ≤ C (‖f‖_𝓗 + ‖∇_y f‖_𝓗)` for every `f ∈ 𝒮_M`. -/
theorem eLpNorm_one_add_norm_mul_le : ∃ C : ℝ, ∀ f : Vec n × Vec n → ℝ, MemSM f →
    eLpNorm (fun p => (1 + ‖p.2‖) * f p) 2 gaussianPhaseMeasure ≤
      ENNReal.ofReal C * (eLpNorm f 2 gaussianPhaseMeasure
        + eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2 gaussianPhaseMeasure) := by
  refine ⟨n + 2, fun f hf => ?_⟩
  have h := toReal_eLpNorm_one_add_norm_mul_le hf
  rw [← ENNReal.ofReal_toReal (memLp_one_add_norm_mul_of_memSM hf).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (memLp_of_memSM hf).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (memLp_gradient_fiber_of_memSM hf).eLpNorm_ne_top,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The linear Gaussian pairing bound** `eq:gaussian-linear-pair` (graph node
`lem:gaussian-polynomial-estimates`, l.2228–2246 of `main-ndim-projection.tex`; proof
l.2287–2288): for every `K` there is a constant `C`, depending only on `n` and `K` (one can take
`C = K (n + 2)`), such that `|∫ P f g M dx dy| ≤ C ‖f‖_𝓗 (‖g‖_𝓗 + ‖∇_y g‖_𝓗)` for every
measurable weight `P` with `|P(x, y)| ≤ K (1 + |y|)` and all `f, g ∈ 𝒮_M`. -/
theorem abs_integral_linear_pair_le (K : ℝ) :
    ∃ C : ℝ, ∀ P : Vec n × Vec n → ℝ, Measurable P → (∀ p, |P p| ≤ K * (1 + ‖p.2‖)) →
      ∀ f g : Vec n × Vec n → ℝ, MemSM f → MemSM g →
        |∫ p, P p * f p * g p ∂gaussianPhaseMeasure| ≤
          C * ((eLpNorm f 2 gaussianPhaseMeasure).toReal *
            ((eLpNorm g 2 gaussianPhaseMeasure).toReal
              + (eLpNorm (fun p => ∇ (fun y => g (p.1, y)) p.2) 2
                gaussianPhaseMeasure).toReal)) := by
  refine ⟨K * (n + 2), fun P _ hP f g hf hg => ?_⟩
  have hK : 0 ≤ K := by
    have h := hP 0
    simp only [Prod.snd_zero, norm_zero, add_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hfL := memLp_of_memSM hf
  have hwL := memLp_one_add_norm_mul_of_memSM hg
  have hint : Integrable (fun p => ‖f p‖ * ‖(1 + ‖p.2‖) * g p‖) gaussianPhaseMeasure :=
    hfL.norm.integrable_mul hwL.norm
  have hpt : ∀ p : Vec n × Vec n,
      |P p * f p * g p| ≤ K * (‖f p‖ * ‖(1 + ‖p.2‖) * g p‖) := fun p => by
    rw [abs_mul, abs_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖p.2‖),
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc |P p| * |f p| * |g p| ≤ K * (1 + ‖p.2‖) * |f p| * |g p| := by
          gcongr
          exact hP p
      _ = K * (|f p| * ((1 + ‖p.2‖) * |g p|)) := by ring
  calc |∫ p, P p * f p * g p ∂gaussianPhaseMeasure|
      ≤ ∫ p, |P p * f p * g p| ∂gaussianPhaseMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ p, K * (‖f p‖ * ‖(1 + ‖p.2‖) * g p‖) ∂gaussianPhaseMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) (hint.const_mul K)
          (Eventually.of_forall hpt)
    _ = K * ∫ p, ‖f p‖ * ‖(1 + ‖p.2‖) * g p‖ ∂gaussianPhaseMeasure := integral_const_mul _ _
    _ ≤ K * ((eLpNorm f 2 gaussianPhaseMeasure).toReal *
          (eLpNorm (fun p => (1 + ‖p.2‖) * g p) 2 gaussianPhaseMeasure).toReal) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le hfL hwL) hK
    _ ≤ K * ((eLpNorm f 2 gaussianPhaseMeasure).toReal *
          ((n + 2) * ((eLpNorm g 2 gaussianPhaseMeasure).toReal
            + (eLpNorm (fun p => ∇ (fun y => g (p.1, y)) p.2) 2
              gaussianPhaseMeasure).toReal))) := by
        gcongr
        exact toReal_eLpNorm_one_add_norm_mul_le hg
    _ = K * (n + 2) * ((eLpNorm f 2 gaussianPhaseMeasure).toReal *
          ((eLpNorm g 2 gaussianPhaseMeasure).toReal
            + (eLpNorm (fun p => ∇ (fun y => g (p.1, y)) p.2) 2
              gaussianPhaseMeasure).toReal)) := by ring

/-- **The quadratic Gaussian pairing bound** `eq:gaussian-quadratic-pair` (graph node
`lem:gaussian-polynomial-estimates`, l.2228–2235 and l.2247–2261 of `main-ndim-projection.tex`;
proof l.2289–2290): for every `K` there is a constant `C`, depending only on `n` and `K` (one can
take `C = K (n + 2)²`), such that
`|∫ P f g M dx dy| ≤ C (‖f‖_𝓗 + ‖∇_y f‖_𝓗)(‖g‖_𝓗 + ‖∇_y g‖_𝓗)` for every measurable weight `P`
with `|P(x, y)| ≤ K (1 + |y|)²` and all `f, g ∈ 𝒮_M`. -/
theorem abs_integral_quadratic_pair_le (K : ℝ) :
    ∃ C : ℝ, ∀ P : Vec n × Vec n → ℝ, Measurable P → (∀ p, |P p| ≤ K * (1 + ‖p.2‖) ^ 2) →
      ∀ f g : Vec n × Vec n → ℝ, MemSM f → MemSM g →
        |∫ p, P p * f p * g p ∂gaussianPhaseMeasure| ≤
          C * (((eLpNorm f 2 gaussianPhaseMeasure).toReal
              + (eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2
                gaussianPhaseMeasure).toReal) *
            ((eLpNorm g 2 gaussianPhaseMeasure).toReal
              + (eLpNorm (fun p => ∇ (fun y => g (p.1, y)) p.2) 2
                gaussianPhaseMeasure).toReal)) := by
  refine ⟨K * (n + 2) ^ 2, fun P _ hP f g hf hg => ?_⟩
  have hK : 0 ≤ K := by
    have h := hP 0
    simp only [Prod.snd_zero, norm_zero, add_zero, one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hvL := memLp_one_add_norm_mul_of_memSM hf
  have hwL := memLp_one_add_norm_mul_of_memSM hg
  have hint : Integrable (fun p => ‖(1 + ‖p.2‖) * f p‖ * ‖(1 + ‖p.2‖) * g p‖)
      gaussianPhaseMeasure :=
    hvL.norm.integrable_mul hwL.norm
  have hpt : ∀ p : Vec n × Vec n,
      |P p * f p * g p| ≤ K * (‖(1 + ‖p.2‖) * f p‖ * ‖(1 + ‖p.2‖) * g p‖) := fun p => by
    rw [abs_mul, abs_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖p.2‖), Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc |P p| * |f p| * |g p| ≤ K * (1 + ‖p.2‖) ^ 2 * |f p| * |g p| := by
          gcongr
          exact hP p
      _ = K * ((1 + ‖p.2‖) * |f p| * ((1 + ‖p.2‖) * |g p|)) := by ring
  have hAf : 0 ≤ (eLpNorm f 2 gaussianPhaseMeasure).toReal +
      (eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2 gaussianPhaseMeasure).toReal := by
    positivity
  calc |∫ p, P p * f p * g p ∂gaussianPhaseMeasure|
      ≤ ∫ p, |P p * f p * g p| ∂gaussianPhaseMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ p, K * (‖(1 + ‖p.2‖) * f p‖ * ‖(1 + ‖p.2‖) * g p‖) ∂gaussianPhaseMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) (hint.const_mul K)
          (Eventually.of_forall hpt)
    _ = K * ∫ p, ‖(1 + ‖p.2‖) * f p‖ * ‖(1 + ‖p.2‖) * g p‖ ∂gaussianPhaseMeasure :=
        integral_const_mul _ _
    _ ≤ K * ((eLpNorm (fun p => (1 + ‖p.2‖) * f p) 2 gaussianPhaseMeasure).toReal *
          (eLpNorm (fun p => (1 + ‖p.2‖) * g p) 2 gaussianPhaseMeasure).toReal) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le hvL hwL) hK
    _ ≤ K * (((n + 2) * ((eLpNorm f 2 gaussianPhaseMeasure).toReal
            + (eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2
              gaussianPhaseMeasure).toReal)) *
          ((n + 2) * ((eLpNorm g 2 gaussianPhaseMeasure).toReal
            + (eLpNorm (fun p => ∇ (fun y => g (p.1, y)) p.2) 2
              gaussianPhaseMeasure).toReal))) := by
        gcongr
        · exact toReal_eLpNorm_one_add_norm_mul_le hf
        · exact toReal_eLpNorm_one_add_norm_mul_le hg
    _ = K * (n + 2) ^ 2 * (((eLpNorm f 2 gaussianPhaseMeasure).toReal
            + (eLpNorm (fun p => ∇ (fun y => f (p.1, y)) p.2) 2
              gaussianPhaseMeasure).toReal) *
          ((eLpNorm g 2 gaussianPhaseMeasure).toReal
            + (eLpNorm (fun p => ∇ (fun y => g (p.1, y)) p.2) 2
              gaussianPhaseMeasure).toReal)) := by ring

end StationaryKFP
