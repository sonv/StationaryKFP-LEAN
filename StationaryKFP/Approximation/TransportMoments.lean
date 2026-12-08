/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Polynomial velocity moments of the transport operator

Graph node `lem:T-structure#polynomial-moment` of `main-ndim-projection.tex` (commit `1f1676f`):
the identities `eq:T-polynomial-moment`, `eq:T-projection` and `eq:T-first-moment` of
`lem:T-structure` (l.1203–1222, proof l.1271–1276). For the transport operator `𝒯`
(`transportOperator`, l.1125–1137), the transport coefficient `𝓑 = (D_x b)(b + y)`
(`transportCoeff`, `eq:B-W-def`, l.1120–1124) and the Maxwellian projection
`Π f(x) = ∫ f(x, y) M(y) dy` (`maxwellianProjection`):

- `maxwellianProjection_mul_transportOperator` (`eq:T-polynomial-moment`):
  `Π(P 𝒯f) = ∇ₓ·Π(P (b + y) f) + Π((𝓑·∇_y P) f)`;
- `maxwellianProjection_transportOperator` (`eq:T-projection`, the case `P = 1`):
  `Π 𝒯f = ∇ₓ·∫ (b + y) f M dy`;
- `maxwellianProjection_coord_mul_transportOperator` (`eq:T-first-moment`, the case `P = yᵢ`):
  `Π(yᵢ 𝒯f) = ∂_{x_j} Π(yᵢ (b_j + y_j) f) + Π(𝓑ᵢ f)`.

The proof is the source's (l.1271–1276). Multiply the divergence form `eq:T`,
`𝒯f = (b + y)·∇ₓf − M⁻¹ ∇_y·(M 𝓑 f)` (`transportOperator_eq`), by `P M` and integrate in `y`.
The spatial term is `∇ₓ·Π(P (b + y) f)`, because `∇ₓ·b = 0` and `P M` does not depend on `x`; here
`∇ₓ` is moved out of the velocity integral by `hasFDerivAt_integral_mul_maxwellian`. The velocity
term is integrated by parts in `y`, coordinate by coordinate, which moves the derivative onto `P`.

The source states the identities "for any polynomial `p = p(y)` for which the integrations by parts
are justified" (l.1203). Here `P` is any `C¹` function which, with its derivative, grows at most
polynomially (a polynomial is one), and the justification is made explicit: `f` is `C¹`, and `f`
and `Df` are bounded, uniformly in `x`, by a function `G(y)` all of whose polynomial moments
`∫ (1 + |y|)^N G M dy` are finite. The drift `b` is `C¹` and incompressible.
-/

public section

open MeasureTheory Filter Set
open scoped Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Functions of polynomial growth -/

/-- `u` is continuous and grows at most polynomially. -/
private def PolyGrowth (u : Vec n → ℝ) : Prop :=
  Continuous u ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ y, |u y| ≤ C * (1 + ‖y‖) ^ N

private theorem PolyGrowth.const (c : ℝ) : PolyGrowth fun _ : Vec n => c :=
  ⟨continuous_const, |c|, 0, fun _ => by simp⟩

private theorem PolyGrowth.coord (i : Fin n) : PolyGrowth fun y : Vec n => y i := by
  refine ⟨by fun_prop, 1, 1, fun y => ?_⟩
  have h : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  simp only [pow_one, one_mul]
  linarith

private theorem PolyGrowth.mul {u v : Vec n → ℝ} (hu : PolyGrowth u) (hv : PolyGrowth v) :
    PolyGrowth fun y => u y * v y := by
  obtain ⟨huc, C, N, hC⟩ := hu
  obtain ⟨hvc, C', N', hC'⟩ := hv
  refine ⟨huc.mul hvc, C * C', N + N', fun y => ?_⟩
  calc |u y * v y| = |u y| * |v y| := abs_mul _ _
    _ ≤ (C * (1 + ‖y‖) ^ N) * (C' * (1 + ‖y‖) ^ N') :=
        mul_le_mul (hC y) (hC' y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
    _ = C * C' * (1 + ‖y‖) ^ (N + N') := by ring

private theorem PolyGrowth.sub {u v : Vec n → ℝ} (hu : PolyGrowth u) (hv : PolyGrowth v) :
    PolyGrowth fun y => u y - v y := by
  obtain ⟨huc, C, N, hC⟩ := hu
  obtain ⟨hvc, C', N', hC'⟩ := hv
  refine ⟨huc.sub hvc, C + C', N + N', fun y => ?_⟩
  have hr : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have h0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have h0' : 0 ≤ C' := by simpa using (abs_nonneg _).trans (hC' 0)
  calc |u y - v y| ≤ |u y| + |v y| := abs_sub _ _
    _ ≤ C * (1 + ‖y‖) ^ N + C' * (1 + ‖y‖) ^ N' := add_le_add (hC y) (hC' y)
    _ ≤ C * (1 + ‖y‖) ^ (N + N') + C' * (1 + ‖y‖) ^ (N + N') := by
        gcongr <;> first | exact hr | omega
    _ = (C + C') * (1 + ‖y‖) ^ (N + N') := by ring

/-- A function of polynomial growth times a continuous function bounded by `G` is integrable
against `M`, when `(1 + |y|)^N G M` is integrable for every `N`. -/
private theorem PolyGrowth.integrable_mul_mul {G : Vec n → ℝ}
    (hG : ∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y)
    {u v : Vec n → ℝ} (hu : PolyGrowth u) (hv : Continuous v) (hvG : ∀ y, |v y| ≤ G y) :
    Integrable fun y => u y * v y * maxwellian y := by
  obtain ⟨huc, C, N, hC⟩ := hu
  refine ((hG N).const_mul C).mono'
    ((huc.mul hv).mul contDiff_maxwellian.continuous).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hM0 : 0 ≤ maxwellian y := (maxwellian_pos y).le
  have h0 : 0 ≤ C * (1 + ‖y‖) ^ N := (abs_nonneg _).trans (hC y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
  calc |u y| * |v y| * maxwellian y ≤ C * (1 + ‖y‖) ^ N * G y * maxwellian y := by
        gcongr
        all_goals first | exact hC y | exact hvG y
    _ = C * ((1 + ‖y‖) ^ N * G y * maxwellian y) := by ring

/-! ### Partial derivatives and the dominating function -/

/-- A single dominating function for `f` and `Df`. -/
private theorem exists_dominating {f : Vec n × Vec n → ℝ}
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y) :
    ∃ G : Vec n → ℝ, (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
      ∀ x y, |f (x, y)| ≤ G y ∧ ‖fderiv ℝ f (x, y)‖ ≤ G y := by
  obtain ⟨G₀, hG₀, hfG₀⟩ := hf_dom 0 zero_le_one
  obtain ⟨G₁, hG₁, hfG₁⟩ := hf_dom 1 le_rfl
  have h₀ (x y : Vec n) : |f (x, y)| ≤ G₀ y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hfG₀ x y
  have h₁ (x y : Vec n) : ‖fderiv ℝ f (x, y)‖ ≤ G₁ y := by
    simpa only [norm_iteratedFDeriv_one] using hfG₁ x y
  refine ⟨fun y => G₀ y + G₁ y,
    fun N => ((hG₀ N).add (hG₁ N)).congr (ae_of_all _ fun y => ?_), fun x y =>
      ⟨(h₀ x y).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (h₁ x y))),
        (h₁ x y).trans (le_add_of_nonneg_left ((abs_nonneg _).trans (h₀ x y)))⟩⟩
  simp only [Pi.add_apply]
  ring

private theorem hasFDerivAt_fst {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (x y : Vec n) :
    HasFDerivAt (fun x' => f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
  (hf (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

private theorem hasFDerivAt_snd {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (x y : Vec n) :
    HasFDerivAt (fun y' => f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
  (hf (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

/-- `‖∂ₓf‖ ≤ ‖Df‖`. -/
private theorem norm_fderiv_fst_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (x y : Vec n) : ‖fderiv ℝ (fun x' => f (x', y)) x‖ ≤ ‖fderiv ℝ f (x, y)‖ := by
  rw [(hasFDerivAt_fst hf x y).fderiv]
  calc _ ≤ ‖fderiv ℝ f (x, y)‖ * ‖ContinuousLinearMap.inl ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f (x, y)‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inl_le_one ℝ _ _
    _ = ‖fderiv ℝ f (x, y)‖ := mul_one _

/-- `‖∂_y f‖ ≤ ‖Df‖`. -/
private theorem norm_fderiv_snd_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (x y : Vec n) : ‖fderiv ℝ (fun y' => f (x, y')) y‖ ≤ ‖fderiv ℝ f (x, y)‖ := by
  rw [(hasFDerivAt_snd hf x y).fderiv]
  calc _ ≤ ‖fderiv ℝ f (x, y)‖ * ‖ContinuousLinearMap.inr ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f (x, y)‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inr_le_one ℝ _ _
    _ = ‖fderiv ℝ f (x, y)‖ := mul_one _

/-- A partial derivative along a unit coordinate vector is bounded by the full derivative. -/
private theorem abs_apply_single_le (L : Vec n →L[ℝ] ℝ) (j : Fin n) :
    |L (EuclideanSpace.single j 1)| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖L‖ * ‖(EuclideanSpace.single j 1 : Vec n)‖ := L.le_opNorm _
    _ = ‖L‖ := by rw [PiLp.norm_single, norm_one, mul_one]

private theorem continuous_fderiv_fst {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Vec n) : Continuous fun y => fderiv ℝ (fun x' => f (x', y)) x := by
  simp only [fun y => (hasFDerivAt_fst (hf.differentiable one_ne_zero) x y).fderiv]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

private theorem continuous_fderiv_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Vec n) : Continuous fun y => fderiv ℝ (fun y' => f (x, y')) y := by
  simp only [fun y => (hasFDerivAt_snd (hf.differentiable one_ne_zero) x y).fderiv]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

/-- The Gaussian `x`-derivative of `f`, weighted by a function of polynomial growth, is
integrable. -/
private theorem integrable_smul_fderiv_fst {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    {G : Vec n → ℝ} (hG : ∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y)
    (hfG : ∀ x y, ‖fderiv ℝ f (x, y)‖ ≤ G y) {u : Vec n → ℝ} (hu : PolyGrowth u)
    (x : Vec n) :
    Integrable fun y => (u y * maxwellian y) • fderiv ℝ (fun x' => f (x', y)) x := by
  obtain ⟨huc, C, N, hC⟩ := hu
  refine ((hG N).const_mul C).mono'
    ((huc.mul contDiff_maxwellian.continuous).smul
      (continuous_fderiv_fst hf x)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hM0 : 0 ≤ maxwellian y := (maxwellian_pos y).le
  have h0 : 0 ≤ C * (1 + ‖y‖) ^ N * maxwellian y :=
    mul_nonneg ((abs_nonneg _).trans (hC y)) hM0
  have hD := (norm_fderiv_fst_le (hf.differentiable one_ne_zero) x y).trans (hfG x y)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
  calc |u y| * maxwellian y * ‖fderiv ℝ (fun x' => f (x', y)) x‖
      ≤ C * (1 + ‖y‖) ^ N * maxwellian y * G y := by
        gcongr
        exact hC y
    _ = C * ((1 + ‖y‖) ^ N * G y * maxwellian y) := by ring

/-! ### Coordinates -/

private theorem inner_eq_sum_mul (u v : Vec n) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The components of the gradient are the partial derivatives. -/
private theorem gradient_apply_eq_fderiv (g : Vec n → ℝ) (y : Vec n) (i : Fin n) :
    (∇ g y) i = fderiv ℝ g y (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- A linear functional on `ℝⁿ` in coordinates: `L w = ∑ᵢ wᵢ L eᵢ`. -/
private theorem continuousLinearMap_apply_eq_sum (L : Vec n →L[ℝ] ℝ) (w : Vec n) :
    L w = ∑ i, w i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
  simp [map_sum]

/-- The components of `𝓑(x, ·)` grow at most linearly: `𝓑` is affine in `y`. -/
private theorem polyGrowth_transportCoeff_apply (b : Vec n → Vec n) (x : Vec n) (i : Fin n) :
    PolyGrowth fun y => transportCoeff b (x, y) i := by
  refine ⟨?_, ‖fderiv ℝ b x‖ * (1 + ‖b x‖), 1, fun y => ?_⟩
  · simp only [transportCoeff]
    fun_prop
  · have hb := norm_nonneg (b x)
    have hy := norm_nonneg y
    calc |transportCoeff b (x, y) i| ≤ ‖transportCoeff b (x, y)‖ := by
          simpa using PiLp.norm_apply_le (transportCoeff b (x, y)) i
      _ ≤ ‖fderiv ℝ b x‖ * ‖b x + y‖ := (fderiv ℝ b x).le_opNorm _
      _ ≤ ‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖) := by gcongr; exact norm_add_le _ _
      _ ≤ ‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖)) := by gcongr; nlinarith
      _ = ‖fderiv ℝ b x‖ * (1 + ‖b x‖) * (1 + ‖y‖) ^ 1 := by ring

private theorem hasFDerivAt_transportCoeff_apply (b : Vec n → Vec n) (x y : Vec n) (i : Fin n) :
    HasFDerivAt (fun y' => transportCoeff b (x, y') i)
      ((PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp (fderiv ℝ b x)) y := by
  have h : HasFDerivAt (fun y' => transportCoeff b (x, y')) (fderiv ℝ b x) y :=
    (fderiv ℝ b x).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add (b x))
  exact (PiLp.hasFDerivAt_apply 2 (transportCoeff b (x, y)) i).comp y h

/-! ### The velocity term -/

/-- **The velocity term of `eq:T`** (l.1274): integration by parts in `y` moves the velocity
divergence onto `P`, `∫ P ∇_y·(M 𝓑 f) dy = −∫ (𝓑·∇_y P) f M dy`. -/
private theorem integral_mul_divergence_eq (b : Vec n → Vec n) {f : Vec n × Vec n → ℝ}
    (hf : ContDiff ℝ 1 f) {G : Vec n → ℝ}
    (hG : ∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y)
    (hfG : ∀ x y, |f (x, y)| ≤ G y ∧ ‖fderiv ℝ f (x, y)‖ ≤ G y)
    {P : Vec n → ℝ} (hP : ContDiff ℝ 1 P) (hPg : PolyGrowth P)
    (hDP : ∀ i : Fin n, PolyGrowth fun y => fderiv ℝ P y (EuclideanSpace.single i 1))
    (x : Vec n) :
    Integrable (fun y => P y *
        divergence (fun y' => (maxwellian y' * f (x, y')) • transportCoeff b (x, y')) y) ∧
      ∫ y, P y *
          divergence (fun y' => (maxwellian y' * f (x, y')) • transportCoeff b (x, y')) y =
        -∫ y, ⟪transportCoeff b (x, y), ∇ P y⟫ * f (x, y) * maxwellian y := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hPd : Differentiable ℝ P := hP.differentiable one_ne_zero
  have hfc : Continuous fun y => f (x, y) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  set V : Vec n → Vec n := fun y' => (maxwellian y' * f (x, y')) • transportCoeff b (x, y')
    with hV_def
  -- The components `Vᵢ = M f 𝓑ᵢ` and their partial derivatives.
  set Vc : Fin n → Vec n → ℝ := fun i y' => maxwellian y' * f (x, y') * transportCoeff b (x, y') i
    with hVc_def
  have hMf (y : Vec n) : HasFDerivAt (fun y' => maxwellian y' * f (x, y'))
      (maxwellian y • fderiv ℝ (fun y' => f (x, y')) y +
        f (x, y) • (-(maxwellian y) • innerSL ℝ y)) y :=
    (hasFDerivAt_maxwellian y).fun_mul (hasFDerivAt_snd hfd x y).differentiableAt.hasFDerivAt
  have hVc (i : Fin n) (y : Vec n) : HasFDerivAt (Vc i)
      ((maxwellian y * f (x, y)) • (PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp (fderiv ℝ b x) +
        transportCoeff b (x, y) i • (maxwellian y • fderiv ℝ (fun y' => f (x, y')) y +
          f (x, y) • (-(maxwellian y) • innerSL ℝ y))) y :=
    (hMf y).fun_mul (hasFDerivAt_transportCoeff_apply b x y i)
  have hVc_apply (i : Fin n) (y : Vec n) : fderiv ℝ (Vc i) y (EuclideanSpace.single i 1) =
      maxwellian y * f (x, y) * fderiv ℝ b x (EuclideanSpace.single i 1) i +
        transportCoeff b (x, y) i * (maxwellian y *
          fderiv ℝ (fun y' => f (x, y')) y (EuclideanSpace.single i 1) -
            f (x, y) * (maxwellian y * y i)) := by
    rw [(hVc i y).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul]
    ring
  -- The divergence of `V` is the sum of the partial derivatives of its components.
  have hdiv (y : Vec n) :
      divergence V y = ∑ i, fderiv ℝ (Vc i) y (EuclideanSpace.single i 1) := by
    have hVd : DifferentiableAt ℝ V y :=
      (hMf y).differentiableAt.smul
        ((fderiv ℝ b x).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add (b x))).differentiableAt
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (PiLp.hasFDerivAt_apply 2 (V y) i).comp y hVd.hasFDerivAt
    have e : (fun v : Vec n => v i) ∘ V = Vc i := by
      funext y'
      simp only [Function.comp_apply, hV_def, hVc_def, PiLp.smul_apply, smul_eq_mul]
    rw [e] at h
    rw [h.fderiv]
    rfl
  -- Integrability of the three integrands of the integration by parts.
  have hB (i : Fin n) := polyGrowth_transportCoeff_apply b x i
  have I₁ (i : Fin n) : Integrable fun y =>
      fderiv ℝ P y (EuclideanSpace.single i 1) * Vc i y :=
    (((hDP i).mul (hB i)).integrable_mul_mul hG hfc fun y => (hfG x y).1).congr
      (ae_of_all _ fun y => by simp only [hVc_def]; ring)
  have I₂ (i : Fin n) : Integrable fun y =>
      P y * fderiv ℝ (Vc i) y (EuclideanSpace.single i 1) := by
    have h₁ := (hPg.mul ((PolyGrowth.const (fderiv ℝ b x (EuclideanSpace.single i 1) i)).sub
      ((hB i).mul (PolyGrowth.coord i)))).integrable_mul_mul hG hfc fun y => (hfG x y).1
    have h₂ := (hPg.mul (hB i)).integrable_mul_mul hG
      ((continuous_fderiv_snd hf x).clm_apply continuous_const) fun y =>
        (abs_apply_single_le _ i).trans
          ((norm_fderiv_snd_le hfd x y).trans (hfG x y).2)
    refine (h₁.add h₂).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, hVc_apply]
    ring
  have I₃ (i : Fin n) : Integrable fun y => P y * Vc i y :=
    ((hPg.mul (hB i)).integrable_mul_mul hG hfc fun y => (hfG x y).1).congr
      (ae_of_all _ fun y => by simp only [hVc_def]; ring)
  -- Integration by parts in each coordinate direction.
  have hibp (i : Fin n) : ∫ y, P y * fderiv ℝ (Vc i) y (EuclideanSpace.single i 1) =
      -∫ y, fderiv ℝ P y (EuclideanSpace.single i 1) * Vc i y :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (I₁ i) (I₂ i) (I₃ i)
      (fun y _ => hPd y) (fun y _ => (hVc i y).differentiableAt)
  have hsum (y : Vec n) : P y * divergence V y =
      ∑ i, P y * fderiv ℝ (Vc i) y (EuclideanSpace.single i 1) := by
    rw [hdiv, Finset.mul_sum]
  have hfin (y : Vec n) : ∑ i, fderiv ℝ P y (EuclideanSpace.single i 1) * Vc i y =
      ⟪transportCoeff b (x, y), ∇ P y⟫ * f (x, y) * maxwellian y := by
    simp only [inner_eq_sum_mul, gradient_apply_eq_fderiv, Finset.sum_mul, hVc_def]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨(integrable_finsetSum _ fun i _ => I₂ i).congr
    (ae_of_all _ fun y => (hsum y).symm), ?_⟩
  simp only [hsum]
  rw [integral_finsetSum _ fun i _ => I₂ i]
  simp only [hibp, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => I₁ i]
  simp only [hfin]

/-! ### The spatial term -/

/-- **The spatial term of `eq:T`** (l.1272–1273): since `∇ₓ·b = 0` and `P M` does not depend on
`x`, `∫ P (b + y)·∇ₓf M dy = ∇ₓ·Π(P (b + y) f)`. -/
private theorem integral_spatial_eq {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y)
    {P : Vec n → ℝ} (hPg : PolyGrowth P) (x : Vec n) :
    Integrable (fun y => P y * maxwellian y * ⟪b x + y, ∇ (fun x' => f (x', y)) x⟫) ∧
      ∫ y, P y * maxwellian y * ⟪b x + y, ∇ (fun x' => f (x', y)) x⟫ =
        divergence (fun x' => ∫ y, (P y * f (x', y) * maxwellian y) • (b x' + y)) x := by
  obtain ⟨G, hG, hfG⟩ := exists_dominating hf_dom
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hbd : Differentiable ℝ b := hb.differentiable one_ne_zero
  have hfc (x' : Vec n) : Continuous fun y => f (x', y) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hPj (j : Fin n) : PolyGrowth fun y => P y * y j := hPg.mul (PolyGrowth.coord j)
  -- The Gaussian averages `∫ P f M dy` and `∫ P yⱼ f M dy` and their `x`-derivatives.
  have hI₀ := hasFDerivAt_integral_mul_maxwellian hf hf_dom hPg.1 hPg.2 x
  have hI (j : Fin n) := hasFDerivAt_integral_mul_maxwellian hf hf_dom (hPj j).1 (hPj j).2 x
  have hint₀ (x' : Vec n) : Integrable fun y => P y * f (x', y) * maxwellian y :=
    hPg.integrable_mul_mul hG (hfc x') fun y => (hfG x' y).1
  have hint (j : Fin n) (x' : Vec n) : Integrable fun y => P y * y j * f (x', y) * maxwellian y :=
    (hPj j).integrable_mul_mul hG (hfc x') fun y => (hfG x' y).1
  -- The components of the vector field.
  have hcomp (j : Fin n) (x' : Vec n) :
      (∫ y, (P y * f (x', y) * maxwellian y) • (b x' + y)) j =
        b x' j * (∫ y, P y * f (x', y) * maxwellian y) +
          ∫ y, P y * y j * f (x', y) * maxwellian y := by
    have e (j' : Fin n) : (fun y => ((P y * f (x', y) * maxwellian y) • (b x' + y)) j') =
        fun y => b x' j' * (P y * f (x', y) * maxwellian y) +
          P y * y j' * f (x', y) * maxwellian y := by
      funext y
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hint' (j' : Fin n) :
        Integrable fun y => ((P y * f (x', y) * maxwellian y) • (b x' + y)) j' := by
      rw [e j']
      exact ((hint₀ x').const_mul _).add (hint j' x')
    rw [eval_integral_piLp hint', e j, integral_add ((hint₀ x').const_mul _) (hint j x'),
      integral_const_mul]
  set Φ : Vec n → Vec n := fun x' => ∫ y, (P y * f (x', y) * maxwellian y) • (b x' + y)
  have hbj (j : Fin n) : HasFDerivAt (fun x' => b x' j)
      ((PiLp.proj 2 (fun _ : Fin n => ℝ) j).comp (fderiv ℝ b x)) x := by
    have h := (PiLp.hasFDerivAt_apply 2 (b x) j).comp x (hbd x).hasFDerivAt
    exact h
  have hΦj (j : Fin n) := (((hbj j).fun_mul hI₀).add (hI j)).congr_of_eventuallyEq
    (f₁ := fun x' => Φ x' j) (Eventually.of_forall fun x' => by
      simp only [Pi.add_apply]
      exact hcomp j x')
  have hΦd : DifferentiableAt ℝ Φ x :=
    differentiableAt_euclidean.2 fun j => (hΦj j).differentiableAt
  have hΦ' (j : Fin n) : fderiv ℝ Φ x (EuclideanSpace.single j 1) j =
      b x j * (∫ y, (P y * maxwellian y) • fderiv ℝ (fun x' => f (x', y)) x)
          (EuclideanSpace.single j 1) +
        (∫ y, P y * f (x, y) * maxwellian y) * fderiv ℝ b x (EuclideanSpace.single j 1) j +
        (∫ y, (P y * y j * maxwellian y) • fderiv ℝ (fun x' => f (x', y)) x)
          (EuclideanSpace.single j 1) := by
    have h := (PiLp.hasFDerivAt_apply 2 (Φ x) j).comp x hΦd.hasFDerivAt
    rw [show fderiv ℝ Φ x (EuclideanSpace.single j 1) j =
      ((PiLp.proj 2 (fun _ : Fin n => ℝ) j).comp (fderiv ℝ Φ x)) (EuclideanSpace.single j 1)
        from rfl, ← (hΦj j).unique h]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      smul_eq_mul]
  -- The two families of integrands of the spatial term.
  have hA (j : Fin n) : Integrable fun y =>
      P y * maxwellian y * fderiv ℝ (fun x' => f (x', y)) x (EuclideanSpace.single j 1) :=
    (hPg.integrable_mul_mul hG ((continuous_fderiv_fst hf x).clm_apply continuous_const)
      fun y => (abs_apply_single_le _ j).trans
        ((norm_fderiv_fst_le hfd x y).trans (hfG x y).2)).congr
      (ae_of_all _ fun y => by ring)
  have hC (j : Fin n) : Integrable fun y =>
      P y * y j * maxwellian y * fderiv ℝ (fun x' => f (x', y)) x (EuclideanSpace.single j 1) :=
    ((hPj j).integrable_mul_mul hG ((continuous_fderiv_fst hf x).clm_apply continuous_const)
      fun y => (abs_apply_single_le _ j).trans
        ((norm_fderiv_fst_le hfd x y).trans (hfG x y).2)).congr
      (ae_of_all _ fun y => by ring)
  have hpt (y : Vec n) : P y * maxwellian y * ⟪b x + y, ∇ (fun x' => f (x', y)) x⟫ =
      ∑ j, (b x j * (P y * maxwellian y *
          fderiv ℝ (fun x' => f (x', y)) x (EuclideanSpace.single j 1)) +
        P y * y j * maxwellian y *
          fderiv ℝ (fun x' => f (x', y)) x (EuclideanSpace.single j 1)) := by
    rw [real_inner_comm, inner_gradient_left, continuousLinearMap_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.add_apply]
    ring
  have hterm (j : Fin n) : Integrable fun y =>
      b x j * (P y * maxwellian y *
          fderiv ℝ (fun x' => f (x', y)) x (EuclideanSpace.single j 1)) +
        P y * y j * maxwellian y *
          fderiv ℝ (fun x' => f (x', y)) x (EuclideanSpace.single j 1) :=
    ((hA j).const_mul _).add (hC j)
  refine ⟨(integrable_finsetSum _ fun j _ => hterm j).congr
    (ae_of_all _ fun y => (hpt y).symm), ?_⟩
  have hdivΦ : divergence Φ x =
      ∑ j, (b x j * (∫ y, (P y * maxwellian y) • fderiv ℝ (fun x' => f (x', y)) x)
          (EuclideanSpace.single j 1) +
        (∫ y, (P y * y j * maxwellian y) • fderiv ℝ (fun x' => f (x', y)) x)
          (EuclideanSpace.single j 1)) +
      (∫ y, P y * f (x, y) * maxwellian y) * divergence b x := by
    simp only [divergence, hΦ', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hpt]
  rw [integral_finsetSum _ fun j _ => hterm j, hdivΦ, hb_div x, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_add ((hA j).const_mul _) (hC j), integral_const_mul,
    ContinuousLinearMap.integral_apply
      (integrable_smul_fderiv_fst hf hG (fun x y => (hfG x y).2) hPg x),
    ContinuousLinearMap.integral_apply
      (integrable_smul_fderiv_fst hf hG (fun x y => (hfG x y).2) (hPj j) x)]
  simp only [smul_apply, smul_eq_mul]

/-! ### The moment identities -/

/-- **The polynomial moment identity `eq:T-polynomial-moment`** (graph node
`lem:T-structure#polynomial-moment`; `main-ndim-projection.tex` l.1203–1209, proof l.1271–1274):
`Π(P 𝒯f) = ∇ₓ·Π(P (b + y) f) + Π((𝓑·∇_y P) f)`. The source's polynomial `p` is any `C¹` function
`P` of `y` which, with its derivative, grows at most polynomially. Its proviso "for which the
integrations by parts are justified" (l.1203) is the hypothesis `hf_dom`: `f` and `Df` are bounded,
uniformly in `x`, by a function `G(y)` all of whose polynomial moments `∫ (1 + |y|)^N G M dy` are
finite. -/
theorem maxwellianProjection_mul_transportOperator {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y)
    {P : Vec n → ℝ} (hP : ContDiff ℝ 1 P)
    (hP_growth : ∃ K : ℝ, ∃ m : ℕ, ∀ y,
      |P y| ≤ K * (1 + ‖y‖) ^ m ∧ ‖fderiv ℝ P y‖ ≤ K * (1 + ‖y‖) ^ m)
    (x : Vec n) :
    maxwellianProjection (fun q => P q.2 * transportOperator b f q) x =
      divergence (fun x' => ∫ y, (P y * f (x', y) * maxwellian y) • (b x' + y)) x
        + maxwellianProjection (fun q => ⟪transportCoeff b q, ∇ P q.2⟫ * f q) x := by
  obtain ⟨G, hG, hfG⟩ := exists_dominating hf_dom
  obtain ⟨K, m, hK⟩ := hP_growth
  have hPg : PolyGrowth P := ⟨hP.continuous, K, m, fun y => (hK y).1⟩
  have hDP (i : Fin n) : PolyGrowth fun y => fderiv ℝ P y (EuclideanSpace.single i 1) :=
    ⟨(hP.continuous_fderiv one_ne_zero).clm_apply continuous_const, K, m, fun y =>
      (abs_apply_single_le _ i).trans (hK y).2⟩
  obtain ⟨hS, hSeq⟩ := integral_spatial_eq hb hb_div hf hf_dom hPg x
  obtain ⟨hV, hVeq⟩ := integral_mul_divergence_eq b hf hG hfG hP hPg hDP x
  have hpt (y : Vec n) : P y * transportOperator b f (x, y) * maxwellian y =
      P y * maxwellian y * ⟪b x + y, ∇ (fun x' => f (x', y)) x⟫ -
        P y * divergence (fun y' => (maxwellian y' * f (x, y')) • transportCoeff b (x, y')) y := by
    rw [transportOperator_eq hb hb_div hf (x, y)]
    have hM := (maxwellian_pos y).ne'
    field_simp
  simp only [maxwellianProjection, hpt]
  rw [integral_sub hS hV, hSeq, hVeq, sub_neg_eq_add]

/-- **The projection identity `eq:T-projection`** (graph node
`lem:T-structure#polynomial-moment`; `main-ndim-projection.tex` l.1210–1215, proof l.1271–1276):
`Π 𝒯f = ∇ₓ·∫ (b + y) f M dy`, the case `P = 1` of `eq:T-polynomial-moment`, under the same
justification `hf_dom` of the integrations by parts. -/
theorem maxwellianProjection_transportOperator {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y)
    (x : Vec n) :
    maxwellianProjection (transportOperator b f) x =
      divergence (fun x' => ∫ y, (f (x', y) * maxwellian y) • (b x' + y)) x := by
  have h := maxwellianProjection_mul_transportOperator hb hb_div hf hf_dom (P := fun _ => 1)
    contDiff_const ⟨1, 0, fun y => by simp⟩ x
  simp only [one_mul, gradient_fun_const, inner_zero_right, zero_mul] at h
  rw [h, add_eq_left]
  simp [maxwellianProjection]

/-- **The first moment identity `eq:T-first-moment`** (graph node
`lem:T-structure#polynomial-moment`; `main-ndim-projection.tex` l.1216–1222, proof l.1271–1276):
`Π(yᵢ 𝒯f) = ∂_{x_j} Π(yᵢ (b_j + y_j) f) + Π(𝓑ᵢ f)`, with the repeated index `j` summed, the case
`P = yᵢ` of `eq:T-polynomial-moment`, under the same justification `hf_dom` of the integrations by
parts. The sum over `j` of the `x_j`-derivatives is the divergence of the vector field with
components `Π(yᵢ (b_j + y_j) f)`. -/
theorem maxwellianProjection_coord_mul_transportOperator {b : Vec n → Vec n}
    (hb : ContDiff ℝ 1 b) (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y)
    (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun q => q.2 i * transportOperator b f q) x =
      divergence (fun x' => ∫ y, (y i * f (x', y) * maxwellian y) • (b x' + y)) x
        + maxwellianProjection (fun q => transportCoeff b q i * f q) x := by
  set L : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i with hL_def
  have hL (y : Vec n) : HasFDerivAt (fun y : Vec n => y i) L y := L.hasFDerivAt
  have hLn : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun v => by simpa [hL_def] using PiLp.norm_apply_le v i
  have h := maxwellianProjection_mul_transportOperator hb hb_div hf hf_dom
    (P := fun y => y i) L.contDiff ⟨1, 1, fun y => ⟨?_, ?_⟩⟩ x
  · have e (q : Vec n × Vec n) :
        ⟪transportCoeff b q, ∇ (fun y : Vec n => y i) q.2⟫ * f q = transportCoeff b q i * f q := by
      rw [real_inner_comm, inner_gradient_left, (hL q.2).fderiv, hL_def, PiLp.proj_apply]
    simpa only [e] using h
  · simpa using (PiLp.norm_apply_le y i).trans (le_add_of_nonneg_left zero_le_one)
  · rw [(hL y).fderiv, one_mul, pow_one]
    exact hLn.trans (le_add_of_nonneg_right (norm_nonneg y))

end StationaryKFP
