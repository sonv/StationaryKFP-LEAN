/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.IntegrationByParts
import StationaryKFP.Gaussian.PhaseMeasure

/-!
# The energy identity of the Ornstein–Uhlenbeck operator on `𝓗`

The identity `−⟨Lf, f⟩_𝓗 = ‖∇_y f‖²_𝓗` for `f ∈ 𝒮_M`, where `L = Δ_y − y·∇_y` is the
Ornstein–Uhlenbeck operator and `𝓗 = L²(𝕋ⁿ × ℝⁿ; M(y) dx dy)` (`main-ndim-projection.tex`, commit
`1f1676f`, l.1082–1094; `𝒮_M` from `def:SM`, l.1590–1597). It is the step
`−⟨Lh_k, h_k⟩_𝓗 = ‖∇_y h_k‖²_𝓗` of graph node `lem:smooth-microscopic-x-regularity#differentiate`
(l.2545), the edge to graph node `ext:gaussian-ibp`: Gaussian integration by parts in `y` on the
phase space.

The proof integrates the fiber identity `neg_integral_mul_ornsteinUhlenbeck_fiber` of
`ext:gaussian-ibp` over the position. The measure `M(y) dx dy` is the product of `dx` on the cell
and `M(y) dy`, so Fubini's theorem applies. Membership in `𝒮_M` makes every integrand in the
argument integrable on the phase space: each one is bounded by products of two functions of the
form `(1 + |y|)^N |D^j f|` in `𝓗`. Hence the fibers are integrable for almost every `x`. This is
the justification of the integrations by parts on `𝒮_M` that l.2135–2136 calls classical.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Velocity derivatives through the Fréchet derivative -/

/-- The derivative of `y' ↦ F(x, y')` is the derivative of `F` in the `y`-directions. -/
private theorem hasFDerivAt_fiber_snd {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
  hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

/-- `∂_v F(x, ·)(y) = DF(x, y)(0, v)`. -/
private theorem fderiv_fiber_snd_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun y' => F (x, y')) y v = fderiv ℝ F (x, y) (0, v) := by
  rw [(hasFDerivAt_fiber_snd hF).fderiv]
  rfl

/-- `∂_u (A(·) c) = (∂_u A) c` for a differentiable family `A` of continuous linear maps. -/
private theorem fderiv_apply_const_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : E → G →L[ℝ] ℝ} {q : E}
    (hA : DifferentiableAt ℝ A q) (c : G) (u : E) :
    fderiv ℝ (fun q' => A q' c) q u = fderiv ℝ A q u c := by
  rw [fderiv_clm_apply hA (differentiableAt_const c)]
  simp

/-- The second derivative of `f(x, ·)` is the second derivative of `f` in the `y`-directions. -/
private theorem fderiv_fderiv_fiber_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (x y u v : Vec n) :
    fderiv ℝ (fderiv ℝ fun y' => f (x, y')) y u v =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, u) (0, v) := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hg : ContDiff ℝ 2 fun y' => f (x, y') := hf.comp (contDiff_const.prodMk contDiff_id)
  have hDg : Differentiable ℝ (fderiv ℝ fun y' => f (x, y')) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h : (fun y' => fderiv ℝ (fun y'' => f (x, y'')) y' v) =
      fun y' => fderiv ℝ f (x, y') (0, v) :=
    funext fun y' => fderiv_fiber_snd_apply (hf1 _) v
  rw [← fderiv_apply_const_eq (hDg y) v u, h,
    fderiv_fiber_snd_apply (F := fun q => fderiv ℝ f q (0, v))
      ((hDf _).clm_apply (differentiableAt_const _)) u,
    fderiv_apply_const_eq (hDf _) _ _]

/-- `Lf = Σᵢ D²f((0, eᵢ), (0, eᵢ)) − Df(0, y)`. -/
private theorem ornsteinUhlenbeck_eq_sum {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (p : Vec n × Vec n) :
    ornsteinUhlenbeck f p = ∑ i, fderiv ℝ (fderiv ℝ f) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
      - fderiv ℝ f p (0, p.2) := by
  have hΔ : Δ (fun y' => f (p.1, y')) p.2 = ∑ i, fderiv ℝ (fderiv ℝ f) p
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply, fderiv_fderiv_fiber_snd hf]
    simp
  rw [ornsteinUhlenbeck, hΔ, real_inner_comm, inner_gradient_left,
    fderiv_fiber_snd_apply (hf.differentiable two_ne_zero _)]

/-- `|∇_y f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun y => f (p.1, y)) p.2‖ ≤ ‖fderiv ℝ f p‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_fiber_snd (hf p)).fderiv]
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
  simp only [gradient, fun p : Vec n × Vec n => (hasFDerivAt_fiber_snd (hd p)).fderiv]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-! ## Bounds by the Fréchet derivatives -/

private theorem norm_fderiv_fderiv_eq {f : Vec n × Vec n → ℝ} (p : Vec n × Vec n) :
    ‖fderiv ℝ (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- `|Df(0, v)| ≤ ‖Df‖ |v|`. -/
private theorem abs_fderiv_apply_snd_le (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n) (v : Vec n) :
    |fderiv ℝ f p (0, v)| ≤ ‖fderiv ℝ f p‖ * ‖v‖ := by
  have h := (fderiv ℝ f p).le_opNorm (0, v)
  rwa [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v), Real.norm_eq_abs] at h

/-- `|D²f((0, eᵢ), (0, eᵢ))| ≤ ‖D²f‖`. -/
private theorem abs_fderiv_fderiv_apply_le (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n)
    (i : Fin n) :
    |fderiv ℝ (fderiv ℝ f) p (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)| ≤
      ‖fderiv ℝ (fderiv ℝ f) p‖ := by
  have he : ‖((0 : Vec n), EuclideanSpace.single i (1 : ℝ))‖ = 1 := by simp
  have h := (fderiv ℝ (fderiv ℝ f) p).le_opNorm₂ (0, EuclideanSpace.single i 1)
    (0, EuclideanSpace.single i 1)
  rwa [he, mul_one, mul_one, Real.norm_eq_abs] at h

/-- `|Lf| ≤ n ‖D²f‖ + |y| ‖Df‖`. -/
private theorem abs_ornsteinUhlenbeck_le {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (p : Vec n × Vec n) :
    |ornsteinUhlenbeck f p| ≤ n * ‖fderiv ℝ (fderiv ℝ f) p‖ + ‖p.2‖ * ‖fderiv ℝ f p‖ := by
  rw [ornsteinUhlenbeck_eq_sum hf]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_fderiv_fderiv_apply_le f p i).trans ?_
    simp
  · rw [mul_comm]
    exact abs_fderiv_apply_snd_le f p p.2

/-! ## Integration against `M(y) dy` -/

private theorem integrable_mul_maxwellian_of_integrable {F : Vec n → ℝ}
    (hF : Integrable F gaussianVelocityMeasure) : Integrable fun y => F y * maxwellian y := by
  rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
    measurable_ofReal_maxwellian (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hF
  refine hF.congr (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul, mul_comm]

/-! ## The energy identity -/

/-- **The energy identity of `L` on `𝓗`** (graph node
`lem:smooth-microscopic-x-regularity#differentiate`, the step `−⟨Lh_k, h_k⟩_𝓗 = ‖∇_y h_k‖²_𝓗` at
l.2545 of `main-ndim-projection.tex`, by Gaussian integration by parts, graph node
`ext:gaussian-ibp`; `L` and `𝓗` from l.1082–1094, `𝒮_M` from `def:SM`, l.1590–1597): for every
`f ∈ 𝒮_M`, `−⟨Lf, f⟩_𝓗 = ‖∇_y f‖²_𝓗`. -/
theorem neg_integral_ornsteinUhlenbeck_mul_self {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    -∫ p, ornsteinUhlenbeck f p * f p ∂gaussianPhaseMeasure =
      ∫ p, ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure := by
  obtain ⟨hs, -, hL⟩ := hf
  have hf2 : ContDiff ℝ 2 f := hs.of_le (by simp)
  have hd : Differentiable ℝ f := hs.differentiable (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hs).2
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := (contDiff_infty_iff_fderiv.1 hD).2
  -- The functions `(1 + |y|)^N |D^j f|` in `𝓗` that we use.
  have h0 : MemLp (fun p => ‖f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 0
  have h1 : MemLp (fun p => ‖fderiv ℝ f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 1
  have h2 : MemLp (fun p => ‖fderiv ℝ (fderiv ℝ f) p‖) 2 gaussianPhaseMeasure := by
    simpa [norm_fderiv_fderiv_eq] using hL 0 2
  have h1' : MemLp (fun p => (1 + ‖p.2‖) * ‖fderiv ℝ f p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 1 1
  -- Continuity of the integrands.
  have cf : Continuous f := hs.continuous
  have cD : ∀ v : Vec n, Continuous fun p => fderiv ℝ f p (0, v) := fun v =>
    hD.continuous.clm_apply continuous_const
  have cDD : ∀ i : Fin n, Continuous fun p => fderiv ℝ (fderiv ℝ f) p
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := fun i =>
    (hDD.continuous.clm_apply continuous_const).clm_apply continuous_const
  have cL : Continuous (ornsteinUhlenbeck f) := by
    rw [show ornsteinUhlenbeck f = fun p => ∑ i, fderiv ℝ (fderiv ℝ f) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
      - fderiv ℝ f p (0, p.2) from funext (ornsteinUhlenbeck_eq_sum hf2)]
    exact (continuous_finsetSum _ fun i _ => cDD i).sub
      (hD.continuous.clm_apply (continuous_const.prodMk continuous_snd))
  -- Integrability on the phase space.
  have iL : Integrable (fun p => ornsteinUhlenbeck f p * f p) gaussianPhaseMeasure := by
    refine (((h2.integrable_mul h0).const_mul n).add (h1'.integrable_mul h0)).mono'
      (cL.mul cf).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hL' := abs_ornsteinUhlenbeck_le hf2 p
    simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have hy : ‖p.2‖ * ‖fderiv ℝ f p‖ ≤ (1 + ‖p.2‖) * ‖fderiv ℝ f p‖ := by
      gcongr
      linarith
    calc |ornsteinUhlenbeck f p| * |f p|
        ≤ (n * ‖fderiv ℝ (fderiv ℝ f) p‖ + (1 + ‖p.2‖) * ‖fderiv ℝ f p‖) * |f p| := by
          gcongr
          linarith
      _ = n * (‖fderiv ℝ (fderiv ℝ f) p‖ * |f p|) + (1 + ‖p.2‖) * ‖fderiv ℝ f p‖ * |f p| := by
          ring
  have iG : Integrable (fun p => ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2) gaussianPhaseMeasure := by
    refine (h1.integrable_mul h1).mono'
      ((continuous_gradient_fiber (hs.of_le (by simp))).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hg := norm_gradient_fiber_le hd p
    simp only [Pi.mul_apply, norm_pow, norm_norm]
    rw [sq]
    exact mul_le_mul hg hg (norm_nonneg _) (norm_nonneg _)
  have i2 : ∀ i : Fin n, Integrable (fun p => f p * fderiv ℝ (fderiv ℝ f) p
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)) gaussianPhaseMeasure :=
    fun i => (h0.integrable_mul h2).mono' (cf.mul (cDD i)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        gcongr
        exact abs_fderiv_fderiv_apply_le f p i)
  have iy : ∀ i : Fin n, Integrable (fun p => p.2 i * f p * fderiv ℝ f p
      (0, EuclideanSpace.single i 1)) gaussianPhaseMeasure :=
    fun i => (h0.integrable_mul h1').mono'
      ((((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp continuous_snd).mul cf).mul
        (cD _)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        have hi : |p.2 i| ≤ ‖p.2‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 i
        have hD1 := abs_fderiv_apply_snd_le f p (EuclideanSpace.single i 1)
        simp only [PiLp.norm_single, norm_one, mul_one] at hD1
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        calc |p.2 i| * |f p| * |fderiv ℝ f p (0, EuclideanSpace.single i 1)|
            ≤ (1 + ‖p.2‖) * |f p| * ‖fderiv ℝ f p‖ := by
              gcongr
              linarith
          _ = |f p| * ((1 + ‖p.2‖) * ‖fderiv ℝ f p‖) := by ring)
  have i1 : ∀ i : Fin n, Integrable (fun p => f p * fderiv ℝ f p
      (0, EuclideanSpace.single i 1)) gaussianPhaseMeasure :=
    fun i => (h0.integrable_mul h1).mono' (cf.mul (cD _)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        have hD1 := abs_fderiv_apply_snd_le f p (EuclideanSpace.single i 1)
        simp only [PiLp.norm_single, norm_one, mul_one] at hD1
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        gcongr)
  have i11 : ∀ i : Fin n, Integrable (fun p => fderiv ℝ f p (0, EuclideanSpace.single i 1) *
      fderiv ℝ f p (0, EuclideanSpace.single i 1)) gaussianPhaseMeasure :=
    fun i => (h1.integrable_mul h1).mono' ((cD _).mul (cD _)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        have hD1 := abs_fderiv_apply_snd_le f p (EuclideanSpace.single i 1)
        simp only [PiLp.norm_single, norm_one, mul_one] at hD1
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul hD1 hD1 (abs_nonneg _) (norm_nonneg _))
  -- Fubini, and the fiber identity at almost every `x`.
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at iL iG i2 iy i1 i11 ⊢
  rw [integral_prod _ iL, integral_prod _ iG, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => (i2 i).prod_right_ae,
    ae_all_iff.2 fun i => (iy i).prod_right_ae, ae_all_iff.2 fun i => (i1 i).prod_right_ae,
    ae_all_iff.2 fun i => (i11 i).prod_right_ae] with x hx2 hxy hx1 hx11
  have hg : ContDiff ℝ 2 fun y => f (x, y) := hf2.comp (contDiff_const.prodMk contDiff_id)
  have hfib := neg_integral_mul_ornsteinUhlenbeck_fiber hg
    (fun i => (integrable_mul_maxwellian_of_integrable (hx2 i)).congr
      (Eventually.of_forall fun y => by
        simp only
        rw [fderiv_fderiv_fiber_snd hf2]))
    (fun i => (integrable_mul_maxwellian_of_integrable (hxy i)).congr
      (Eventually.of_forall fun y => by
        simp only
        rw [fderiv_fiber_snd_apply (hd _)]))
    (fun i => (integrable_mul_maxwellian_of_integrable (hx1 i)).congr
      (Eventually.of_forall fun y => by
        simp only
        rw [fderiv_fiber_snd_apply (hd _)]))
    (fun i => (integrable_mul_maxwellian_of_integrable (hx11 i)).congr
      (Eventually.of_forall fun y => by
        simp only
        rw [fderiv_fiber_snd_apply (hd _)]))
  rw [integral_gaussianVelocityMeasure, integral_gaussianVelocityMeasure]
  calc -∫ y, maxwellian y • (ornsteinUhlenbeck f (x, y) * f (x, y))
      = -∫ y, f (x, y) * (Δ (fun y' => f (x, y')) y - ⟪y, ∇ (fun y' => f (x, y')) y⟫) *
          maxwellian y := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [ornsteinUhlenbeck, smul_eq_mul]
        ring
    _ = ∫ y, ‖∇ (fun y' => f (x, y')) y‖ ^ 2 * maxwellian y := hfib
    _ = ∫ y, maxwellian y • ‖∇ (fun y' => f ((x, y).1, y')) (x, y).2‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [smul_eq_mul]
        ring

end StationaryKFP
