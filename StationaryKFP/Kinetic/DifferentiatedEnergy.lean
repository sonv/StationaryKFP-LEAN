/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Kinetic.OrnsteinUhlenbeckEnergy
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Torus.Bounded

/-!
# The differentiated energy identity

The energy identity `eq:x-differentiated-energy` of Step 1 of the proof of
`lem:smooth-microscopic-x-regularity` in `main-ndim-projection.tex` (commit `1f1676f`, graph node
`lem:smooth-microscopic-x-regularity#differentiate`, l.2544–2557): if `h ∈ 𝒮_M` solves
`𝒯h − ε⁻¹ Lh = −εR`, the first equation of `eq:stationary-pair-hypotheses` (l.2097–2108), then
`ε⁻¹ Σ_k ‖∇_y h_k‖²_𝓗 = −Σ_k ⟨𝒯h_k, h_k⟩_𝓗 − ε Σ_k ⟨∂_k R, h_k⟩_𝓗 − Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗`,
where `h_k = ∂_{x_k} h` and `Σ_k ‖∇_y h_k‖²_𝓗 = ‖∇_y∇_x h‖²_𝓗`.

The proof takes the `𝓗`-inner product of the differentiated equation
`eq:x-differentiated-stationary-error` (`transportOperator_positionPartial_sub_ornsteinUhlenbeck`)
with `h_k` and uses `−⟨Lh_k, h_k⟩_𝓗 = ‖∇_y h_k‖²_𝓗` (`neg_integral_ornsteinUhlenbeck_mul_self`,
graph node `ext:gaussian-ibp`), since `h_k ∈ 𝒮_M` (`memSM_positionPartial`). The pairings
`⟨𝒯h_k, h_k⟩_𝓗`, `⟨Lh_k, h_k⟩_𝓗` and `⟨[∂_k, 𝒯]h, h_k⟩_𝓗` converge: by the bounds
`eq:B-W-bounds` (l.1170–1180) of `𝓑`, `W` and their position derivatives, and the boundedness of
the derivatives of the smooth periodic flow `b`, each integrand is bounded by products of two
functions `(1 + |y|)^N |D^j h|` in `𝓗`. The source term needs no hypothesis on `R`: by the
differentiated equation, `ε ∂_k R h_k` is a combination of the three convergent integrands.

The three convergence facts are public, as consumer API for the next steps of the lemma:
`integrable_ornsteinUhlenbeck_mul_self`, `integrable_transportOperator_mul_self` and
`integrable_transportCommutator_mul`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Partial derivatives through the Fréchet derivative -/

/-- The derivative of `x' ↦ F(x', y)` is the derivative of `F` in the `x`-directions. -/
private theorem hasFDerivAt_fiber_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {x y : Vec n} (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun x' => F (x', y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

/-- The derivative of `y' ↦ F(x, y')` is the derivative of `F` in the `y`-directions. -/
private theorem hasFDerivAt_fiber_snd {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
  hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

/-- `∂_v F(·, y)(x) = DF(x, y)(v, 0)`. -/
private theorem fderiv_fiber_fst_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {x y : Vec n} (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun x' => F (x', y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  rw [(hasFDerivAt_fiber_fst hF).fderiv]
  rfl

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

/-! ## Bounds by the Fréchet derivatives -/

/-- `‖D_x F‖ ≤ ‖DF‖`. -/
private theorem norm_fderiv_fiber_fst_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {p : Vec n × Vec n} (hF : DifferentiableAt ℝ F p) :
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

/-- `|∇_y f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_snd_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun y => f (p.1, y)) p.2‖ ≤ ‖fderiv ℝ f p‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_fiber_snd (hf p)).fderiv]
  calc ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖
      ≤ ‖fderiv ℝ f p‖ * ‖ContinuousLinearMap.inr ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f p‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inr_le_one ℝ (Vec n) (Vec n)
    _ = ‖fderiv ℝ f p‖ := mul_one _

private theorem continuous_gradient_fiber_fst {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun x' => f (x', p.2)) p.1 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fun p : Vec n × Vec n => (hasFDerivAt_fiber_fst (hd p)).fderiv]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private theorem continuous_gradient_fiber_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun y => f (p.1, y)) p.2 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fun p : Vec n × Vec n => (hasFDerivAt_fiber_snd (hd p)).fderiv]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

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

/-! ## Convergence of the pairings -/

/-- `⟨Lf, f⟩_𝓗` converges for `f ∈ 𝒮_M`. -/
theorem integrable_ornsteinUhlenbeck_mul_self {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    Integrable (fun p => ornsteinUhlenbeck f p * f p) gaussianPhaseMeasure := by
  obtain ⟨hs, -, hL⟩ := hf
  have hf2 : ContDiff ℝ 2 f := hs.of_le (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hs).2
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := (contDiff_infty_iff_fderiv.1 hD).2
  have h0 : MemLp (fun p => ‖f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 0
  have h2 : MemLp (fun p => ‖fderiv ℝ (fderiv ℝ f) p‖) 2 gaussianPhaseMeasure := by
    simpa [norm_fderiv_fderiv_eq] using hL 0 2
  have h1' : MemLp (fun p => (1 + ‖p.2‖) * ‖fderiv ℝ f p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 1 1
  have cL : Continuous (ornsteinUhlenbeck f) := by
    rw [show ornsteinUhlenbeck f = fun p => ∑ i, fderiv ℝ (fderiv ℝ f) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
      - fderiv ℝ f p (0, p.2) from funext (ornsteinUhlenbeck_eq_sum hf2)]
    exact (continuous_finsetSum _ fun i _ =>
      (hDD.continuous.clm_apply continuous_const).clm_apply continuous_const).sub
        (hD.continuous.clm_apply (continuous_const.prodMk continuous_snd))
  refine (((h2.integrable_mul h0).const_mul n).add (h1'.integrable_mul h0)).mono'
    (cL.mul hs.continuous).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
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

private theorem contDiff_transportCoeff {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (transportCoeff b) :=
  (((contDiff_infty_iff_fderiv.1 hb).2).comp contDiff_fst).clm_apply
    ((hb.comp contDiff_fst).add contDiff_snd)

private theorem contDiff_transportWeight {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (transportWeight b) :=
  ContDiff.inner ℝ contDiff_snd (contDiff_transportCoeff hb)

/-- `⟨𝒯f, f⟩_𝓗` converges for `f ∈ 𝒮_M` and a smooth periodic `b`. -/
theorem integrable_transportOperator_mul_self {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    Integrable (fun p => transportOperator b f p * f p) gaussianPhaseMeasure := by
  obtain ⟨hs, -, hL⟩ := hf
  have hd : Differentiable ℝ f := hs.differentiable (by simp)
  obtain ⟨Kb, hKb⟩ := hb_per.exists_norm_le hb.continuous
  obtain ⟨CB, hCB⟩ := norm_iteratedFDeriv_transportCoeff_le hb hb_per 0
  obtain ⟨CW, hCW⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 0
  simp only [norm_iteratedFDeriv_zero] at hCB hCW
  have hKb0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0)
  have hCB0 : 0 ≤ CB := by simpa using (norm_nonneg _).trans (hCB 0 0)
  have h0 : MemLp (fun p => ‖f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 0
  have h11 : MemLp (fun p => (1 + ‖p.2‖) * ‖fderiv ℝ f p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 1 1
  have h20 : MemLp (fun p => (1 + ‖p.2‖) ^ 2 * ‖f p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 2 0
  have hT : transportOperator b f = fun p =>
      ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫
        - ⟪transportCoeff b p, ∇ (fun y => f (p.1, y)) p.2⟫ + transportWeight b p * f p :=
    funext (transportOperator_eq_decomposition (hb.of_le (by simp)) (hs.of_le (by simp)))
  have cT : Continuous (transportOperator b f) := by
    rw [hT]
    exact ((((hb.continuous.comp continuous_fst).add continuous_snd).inner
      (continuous_gradient_fiber_fst (hs.of_le (by simp)))).sub
        ((contDiff_transportCoeff hb).continuous.inner
          (continuous_gradient_fiber_snd (hs.of_le (by simp))))).add
      ((contDiff_transportWeight hb).continuous.mul hs.continuous)
  refine (((h11.integrable_mul h0).const_mul (Kb + 1 + CB)).add
    ((h20.integrable_mul h0).const_mul CW)).mono' (cT.mul hs.continuous).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hDf := norm_nonneg (fderiv ℝ f p)
  have hy := norm_nonneg p.2
  have e₁ : |⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫| ≤ (Kb + ‖p.2‖) * ‖fderiv ℝ f p‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_add_le _ _).trans
      (add_le_add (hKb _) le_rfl)) (norm_gradient_fiber_fst_le hd p) (norm_nonneg _)
      (by linarith))
  have e₂ : |⟪transportCoeff b p, ∇ (fun y => f (p.1, y)) p.2⟫| ≤
      CB * (1 + ‖p.2‖) * ‖fderiv ℝ f p‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hCB p.1 p.2)
      (norm_gradient_fiber_snd_le hd p) (norm_nonneg _) (by positivity))
  have e₃ : |transportWeight b p| ≤ CW * (1 + ‖p.2‖) ^ 2 := by
    simpa only [Real.norm_eq_abs] using hCW p.1 p.2
  have hkey : Kb + ‖p.2‖ + CB * (1 + ‖p.2‖) ≤ (Kb + 1 + CB) * (1 + ‖p.2‖) := by
    nlinarith [mul_nonneg hKb0 hy]
  rw [hT]
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  calc |⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫
          - ⟪transportCoeff b p, ∇ (fun y => f (p.1, y)) p.2⟫ + transportWeight b p * f p| * |f p|
      ≤ ((Kb + ‖p.2‖) * ‖fderiv ℝ f p‖ + CB * (1 + ‖p.2‖) * ‖fderiv ℝ f p‖
          + CW * (1 + ‖p.2‖) ^ 2 * |f p|) * |f p| := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e₁ e₂)) ?_)
        rw [abs_mul]
        gcongr
    _ ≤ (Kb + 1 + CB) * ((1 + ‖p.2‖) * ‖fderiv ℝ f p‖ * |f p|)
          + CW * ((1 + ‖p.2‖) ^ 2 * |f p| * |f p|) := by
        have hf0 := abs_nonneg (f p)
        have h₁ : ((Kb + ‖p.2‖) * ‖fderiv ℝ f p‖ + CB * (1 + ‖p.2‖) * ‖fderiv ℝ f p‖) * |f p| ≤
            (Kb + 1 + CB) * ((1 + ‖p.2‖) * ‖fderiv ℝ f p‖ * |f p|) := by
          have := mul_le_mul_of_nonneg_right hkey (mul_nonneg hDf hf0)
          linarith
        linarith

/-- `⟨[∂_k, 𝒯]h, h_k⟩_𝓗` converges for `h ∈ 𝒮_M` and a smooth periodic `b`. -/
theorem integrable_transportCommutator_mul {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {h : Vec n × Vec n → ℝ} (hh : MemSM h) (k : Fin n) :
    Integrable (fun p => transportCommutator b k h p * positionPartial k h p)
      gaussianPhaseMeasure := by
  have hk := (memSM_positionPartial hh k).1.continuous
  obtain ⟨hs, -, hL⟩ := hh
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  have hB : ContDiff ℝ ∞ (transportCoeff b) := contDiff_transportCoeff hb
  have hW : ContDiff ℝ ∞ (transportWeight b) := contDiff_transportWeight hb
  have hBd : Differentiable ℝ (transportCoeff b) := hB.differentiable (by simp)
  have hWd : Differentiable ℝ (transportWeight b) := hW.differentiable (by simp)
  obtain ⟨K1, hK10, hK1⟩ := hb_per.exists_norm_iteratedFDeriv_le hb 1
  obtain ⟨CB, hCB⟩ := norm_iteratedFDeriv_transportCoeff_le hb hb_per 1
  obtain ⟨CW, hCW⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 1
  simp only [norm_iteratedFDeriv_one] at hK1 hCB hCW
  have hCB0 : 0 ≤ CB := by simpa using (norm_nonneg _).trans (hCB 0 0)
  have he : ‖(EuclideanSpace.single k (1 : ℝ) : Vec n)‖ = 1 := by simp
  have h01 : MemLp (fun p => ‖fderiv ℝ h p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 1
  have h11 : MemLp (fun p => (1 + ‖p.2‖) * ‖fderiv ℝ h p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 1 1
  have h20 : MemLp (fun p => (1 + ‖p.2‖) ^ 2 * ‖h p‖) 2 gaussianPhaseMeasure := by
    simpa using hL 2 0
  have hC : transportCommutator b k h = fun p =>
      ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫
        - ⟪fderiv ℝ (transportCoeff b) p (EuclideanSpace.single k 1, 0),
            ∇ (fun y => h (p.1, y)) p.2⟫
        + fderiv ℝ (transportWeight b) p (EuclideanSpace.single k 1, 0) * h p := by
    funext p
    rw [transportCommutator, fderiv_fiber_fst_apply (hBd p), fderiv_fiber_fst_apply (hWd p)]
  have cC : Continuous (transportCommutator b k h) := by
    rw [hC]
    exact (((((hb.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_const).inner (continuous_gradient_fiber_fst (hs.of_le (by simp)))).sub
        (((hB.continuous_fderiv (by simp)).clm_apply continuous_const).inner
          (continuous_gradient_fiber_snd (hs.of_le (by simp))))).add
      (((hW.continuous_fderiv (by simp)).clm_apply continuous_const).mul hs.continuous)
  refine (((h11.integrable_mul h01).const_mul (K1 + CB)).add
    ((h20.integrable_mul h01).const_mul CW)).mono' (cC.mul hk).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hDh := norm_nonneg (fderiv ℝ h p)
  have hy := norm_nonneg p.2
  have hpk : |positionPartial k h p| ≤ ‖fderiv ℝ h p‖ := by
    have h₁ := (fderiv ℝ (fun x' => h (x', p.2)) p.1).le_opNorm (EuclideanSpace.single k 1)
    rw [he, mul_one, Real.norm_eq_abs] at h₁
    exact h₁.trans (norm_fderiv_fiber_fst_le (hd p))
  have e₁ : |⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫| ≤
      K1 * ‖fderiv ℝ h p‖ := by
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ?_ (norm_gradient_fiber_fst_le hd p) (norm_nonneg _) hK10)
    have h₁ := (fderiv ℝ b p.1).le_opNorm (EuclideanSpace.single k 1)
    rw [he, mul_one] at h₁
    exact h₁.trans (hK1 p.1)
  have e₂ : |⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1 (EuclideanSpace.single k 1),
      ∇ (fun y => h (p.1, y)) p.2⟫| ≤ CB * (1 + ‖p.2‖) * ‖fderiv ℝ h p‖ := by
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ?_ (norm_gradient_fiber_snd_le hd p) (norm_nonneg _) (by positivity))
    have h₁ := (fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1).le_opNorm
      (EuclideanSpace.single k 1)
    rw [he, mul_one] at h₁
    exact h₁.trans (hCB p.1 p.2)
  have e₃ : |fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1)| ≤
      CW * (1 + ‖p.2‖) ^ 2 := by
    have h₁ := (fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1).le_opNorm
      (EuclideanSpace.single k 1)
    rw [he, mul_one, Real.norm_eq_abs] at h₁
    exact h₁.trans (hCW p.1 p.2)
  have hC0 : |transportCommutator b k h p| ≤ K1 * ‖fderiv ℝ h p‖
      + CB * (1 + ‖p.2‖) * ‖fderiv ℝ h p‖ + CW * (1 + ‖p.2‖) ^ 2 * |h p| := by
    rw [transportCommutator]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e₁ e₂)) ?_)
    rw [abs_mul]
    gcongr
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  have hK : K1 * ‖fderiv ℝ h p‖ + CB * (1 + ‖p.2‖) * ‖fderiv ℝ h p‖ ≤
      (K1 + CB) * ((1 + ‖p.2‖) * ‖fderiv ℝ h p‖) := by
    nlinarith [mul_nonneg (mul_nonneg hK10 hy) hDh]
  calc |transportCommutator b k h p| * |positionPartial k h p|
      ≤ (K1 * ‖fderiv ℝ h p‖ + CB * (1 + ‖p.2‖) * ‖fderiv ℝ h p‖
          + CW * (1 + ‖p.2‖) ^ 2 * |h p|) * ‖fderiv ℝ h p‖ :=
        mul_le_mul hC0 hpk (abs_nonneg _) ((abs_nonneg _).trans hC0)
    _ ≤ (K1 + CB) * ((1 + ‖p.2‖) * ‖fderiv ℝ h p‖ * ‖fderiv ℝ h p‖)
          + CW * ((1 + ‖p.2‖) ^ 2 * |h p| * ‖fderiv ℝ h p‖) := by
        have := mul_le_mul_of_nonneg_right hK hDh
        linarith

/-! ## The energy identity -/

/-- **The differentiated energy identity** `eq:x-differentiated-energy` (graph node
`lem:smooth-microscopic-x-regularity#differentiate`, l.2544–2557 of `main-ndim-projection.tex`):
if `h ∈ 𝒮_M` solves `𝒯h − ε⁻¹ Lh = −εR`, the first equation of `eq:stationary-pair-hypotheses`
(l.2101–2108), and `b` is smooth and periodic, then, with `h_k = ∂_{x_k} h`,
`ε⁻¹ Σ_k ‖∇_y h_k‖²_𝓗 = −Σ_k ⟨𝒯h_k, h_k⟩_𝓗 − ε Σ_k ⟨∂_k R, h_k⟩_𝓗 − Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗`.
No hypothesis on `R` is needed. -/
theorem inv_mul_sum_integral_norm_gradient_positionPartial_sq {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} {h R : Vec n × Vec n → ℝ}
    (hh : MemSM h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) :
    ε⁻¹ * ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure =
      -∑ k, ∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
          ∂gaussianPhaseMeasure
        - ε * ∑ k, ∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure
        - ∑ k, ∫ p, transportCommutator b k h p * positionPartial k h p
          ∂gaussianPhaseMeasure := by
  have key : ∀ k : Fin n,
      ε⁻¹ * ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure =
        -∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
            ∂gaussianPhaseMeasure
          - ε * ∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure
          - ∫ p, transportCommutator b k h p * positionPartial k h p ∂gaussianPhaseMeasure := by
    intro k
    have hk : MemSM (positionPartial k h) := memSM_positionPartial hh k
    have iT := integrable_transportOperator_mul_self hb hb_per hk
    have iL := integrable_ornsteinUhlenbeck_mul_self hk
    have iC := integrable_transportCommutator_mul hb hb_per hh k
    have hpt : (fun p => ε * (positionPartial k R p * positionPartial k h p)) = fun p =>
        ε⁻¹ * (ornsteinUhlenbeck (positionPartial k h) p * positionPartial k h p)
          - transportOperator b (positionPartial k h) p * positionPartial k h p
          - transportCommutator b k h p * positionPartial k h p := by
      funext p
      linear_combination (positionPartial k h p) *
        transportOperator_positionPartial_sub_ornsteinUhlenbeck hb hh.1 heq k p
    have hint : ε * ∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure =
        ε⁻¹ * ∫ p, ornsteinUhlenbeck (positionPartial k h) p * positionPartial k h p
            ∂gaussianPhaseMeasure
          - ∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
            ∂gaussianPhaseMeasure
          - ∫ p, transportCommutator b k h p * positionPartial k h p ∂gaussianPhaseMeasure := by
      rw [← integral_const_mul, hpt, integral_sub ((iL.const_mul _).sub' iT) iC,
        integral_sub (iL.const_mul _) iT, integral_const_mul]
    rw [← neg_integral_ornsteinUhlenbeck_mul_self hk]
    linear_combination hint
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => key k

end StationaryKFP
