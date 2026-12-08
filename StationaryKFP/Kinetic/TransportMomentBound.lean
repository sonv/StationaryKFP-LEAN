/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Approximation.TransportMoments
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.ParametricIntegral
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.FiberDomination
import StationaryKFP.Kinetic.FluxDefectMoment
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Torus.Bounded
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The transport moment bound

Step 2 ("Transport term") of the proof of `lem:stationary-flux-defect-estimate` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:stationary-flux-defect-estimate#transport-term`, l.2889–2924), for a function `f` of the
class `𝒮_M` (`def:SM`, l.1592–1597). The source applies it to `r = (I − Π) h`, which is in `𝒮_M`
by `MemSM.sub_maxwellianProjection_fst`.

- `maxwellianProjection_coord_mul_transportOperator_eq_add`:
  `Π(yᵢ 𝒯f) = Π(yᵢ (b + y)·∇ₓf) + Π(𝓑ᵢ f)` (l.2891–2895). By `eq:T-first-moment`
  (l.1216–1222, `maxwellianProjection_coord_mul_transportOperator`),
  `Π(yᵢ 𝒯f) = ∂_{x_j} Π(yᵢ (b_j + y_j) f) + Π(𝓑ᵢ f)`; the spatial divergence is
  `Σ_j [Π(yᵢ (b_j + y_j) ∂_j f) + Π(yᵢ f) ∂_j b_j]`, and `∇ₓ·b = 0` removes the last sum.
- `torusL2Norm_integral_transportOperator_smul_le`: there is `C_b ≥ 0`, depending only on `n`
  and the sup norms of `b` and `D_x b`, with
  `‖∫ y 𝒯f M dy‖_{L²} ≤ C_b (‖∇ₓf‖_𝓗 + ‖f‖_𝓗)` for every `f ∈ 𝒮_M` (l.2896–2910).

The norms of `𝓗 = L²(M(y) dx dy)` (l.640–652 and l.1089–1094) are integrals over
`gaussianPhaseMeasure`: `‖f‖²_𝓗 = ∫ f²` and `‖∇ₓf‖²_𝓗 = Σ_k ∫ (∂_{x_k} f)²`, with
`∂_{x_k} f = positionPartial k f`.

The proof of the bound is the source's (l.2896–2898). The coefficients `yᵢ (b_k + y_k)` and `𝓑ᵢ`
are bounded by `c (1 + |y|)²`, with `c` depending only on the sup norms of `b` and `D_x b` (a
smooth periodic `b` and its derivative are bounded, `Torus/Bounded`), so their `L²(M dy)` norms
are bounded uniformly in `x` by the Gaussian moment of order four (`ext:gaussian-moments`).
Cauchy–Schwarz in `y` at a fixed `x` bounds the `i`-th coordinate `Π(yᵢ 𝒯f)(x)` of the moment
field by the `L²(M dy)` norms of `∂_{x_k} f(x, ·)` and `f(x, ·)`, and integration in `x` (Fubini
for `M(y) dx dy = dx ⊗ M(y) dy`) gives the `𝓗` norms. The fibers are in `L²(M dy)` for almost
every `x`, by Fubini. The fiber pairings, `x`-differentiations and integrations by parts are
classical on `𝒮_M`, as l.2135–2136 says (`MemSM.exists_iteratedFDeriv_le`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Functions of polynomial growth

These helpers, and the spatial term `integral_spatial_eq` below, repeat private lemmas of
`StationaryKFP.Approximation.TransportMoments`. -/

/-- `u` is continuous and grows at most polynomially. -/
private def PolyGrowth (u : Vec n → ℝ) : Prop :=
  Continuous u ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ y, |u y| ≤ C * (1 + ‖y‖) ^ N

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

/-! ### The spatial term -/

/-- **The spatial term of `eq:T`** (l.1272–1273): since `∇ₓ·b = 0` and `P M` does not depend on
`x`, `∫ P (b + y)·∇ₓf M dy = ∇ₓ·Π(P (b + y) f)`. -/
private theorem integral_spatial_eq {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_dom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y)
    {P : Vec n → ℝ} (hPg : PolyGrowth P) (x : Vec n) :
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

/-! ### The first moment of the transport operator -/

/-- **`Π(yᵢ 𝒯f) = Π(yᵢ (b + y)·∇ₓf) + Π(𝓑ᵢ f)`** (graph node
`lem:stationary-flux-defect-estimate#transport-term`; `main-ndim-projection.tex` l.2891–2895,
the source's `r` being any `f ∈ 𝒮_M`). By `eq:T-first-moment` (l.1216–1222),
`Π(yᵢ 𝒯f) = ∂_{x_j} Π(yᵢ (b_j + y_j) f) + Π(𝓑ᵢ f)`, and since `∇ₓ·b = 0` and `yᵢ M` does not
depend on `x`, the divergence term is `Π(yᵢ (b + y)·∇ₓf)`. The `x`-differentiation under the
velocity integral is classical on `𝒮_M` (l.2135–2136). -/
theorem maxwellianProjection_coord_mul_transportOperator_eq_add {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ}
    (hf : MemSM f) (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun p => p.2 i * transportOperator b f p) x =
      maxwellianProjection (fun p => p.2 i * ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫) x
        + maxwellianProjection (fun p => transportCoeff b p i * f p) x := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hdom : ∀ k ≤ 1, ∃ G : Vec n → ℝ,
      (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
        ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y := fun k _ => hf.exists_iteratedFDeriv_le k
  rw [maxwellianProjection_coord_mul_transportOperator hb1 hb_div hf1 hdom i x,
    ← integral_spatial_eq hb1 hb_div hf1 hdom (PolyGrowth.coord i) x]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-! ### `L²` facts -/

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

/-- **Cauchy–Schwarz** in `L²(μ)`: `(∫ u v)² ≤ (∫ u²)(∫ v²)`. -/
private theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ a, u a * v a ∂μ) ^ 2 ≤ (∫ a, u a ^ 2 ∂μ) * ∫ a, v a ^ 2 ∂μ := by
  have huv : Integrable (fun a => u a * v a) μ := hu.integrable_mul hv
  have hu2 := hu.integrable_sq
  have hv2 := hv.integrable_sq
  have key (t : ℝ) : 0 ≤ (∫ a, v a ^ 2 ∂μ) * (t * t) + (-2 * ∫ a, u a * v a ∂μ) * t
      + ∫ a, u a ^ 2 ∂μ := by
    have hpt : (fun a => (u a - t * v a) ^ 2) =
        fun a => (t * t) * v a ^ 2 + (-2 * t) * (u a * v a) + u a ^ 2 := by
      funext a
      ring
    have e : ∫ a, (u a - t * v a) ^ 2 ∂μ = (∫ a, v a ^ 2 ∂μ) * (t * t)
        + (-2 * ∫ a, u a * v a ∂μ) * t + ∫ a, u a ^ 2 ∂μ := by
      have h1 : Integrable (fun a => t * t * v a ^ 2 + -2 * t * (u a * v a)) μ :=
        (hv2.const_mul _).add (huv.const_mul _)
      rw [hpt, integral_add h1 hu2, integral_add (hv2.const_mul _) (huv.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun a => sq_nonneg _
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-! ### The Gaussian velocity measure -/

/-- `g ∈ L¹(M dy)` when `g M ∈ L¹(dy)`. -/
private theorem integrable_gaussianVelocityMeasure_of_mul {g : Vec n → ℝ}
    (hg : Integrable fun y => g y * maxwellian y) : Integrable g gaussianVelocityMeasure := by
  rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
    measurable_ofReal_maxwellian (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hg.congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul, mul_comm]

/-- The Gaussian moment of order four is finite. -/
private theorem integrable_one_add_norm_pow_four :
    Integrable (fun y : Vec n => (1 + ‖y‖) ^ 4) gaussianVelocityMeasure :=
  integrable_gaussianVelocityMeasure_of_mul (integrable_one_add_norm_pow_mul_maxwellian 4)

/-- A continuous function bounded by `c (1 + |y|)²` is in `L²(M dy)`. -/
private theorem memLp_of_abs_le {u : Vec n → ℝ} (hu : Continuous u) {c : ℝ}
    (huc : ∀ y, |u y| ≤ c * (1 + ‖y‖) ^ 2) : MemLp u 2 gaussianVelocityMeasure := by
  refine (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2
    ((integrable_one_add_norm_pow_four.const_mul (c ^ 2)).mono'
      (hu.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_))
  rw [Real.norm_eq_abs, abs_pow]
  calc |u y| ^ 2 ≤ (c * (1 + ‖y‖) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (huc y) 2
    _ = c ^ 2 * (1 + ‖y‖) ^ 4 := by ring

/-- **Cauchy–Schwarz in `y`** (l.2896–2897) with a coefficient bounded by `c (1 + |y|)²`:
`(∫ u v M dy)² ≤ c² (∫ (1 + |y|)⁴ M dy) ∫ v² M dy`. -/
private theorem sq_integral_mul_le_of_abs_le {u v : Vec n → ℝ} (hu : Continuous u) {c : ℝ}
    (huc : ∀ y, |u y| ≤ c * (1 + ‖y‖) ^ 2) (hv : MemLp v 2 gaussianVelocityMeasure) :
    (∫ y, u y * v y ∂gaussianVelocityMeasure) ^ 2 ≤
      c ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 4 ∂gaussianVelocityMeasure) *
        ∫ y, v y ^ 2 ∂gaussianVelocityMeasure := by
  have huL := memLp_of_abs_le hu huc
  have h2 : ∫ y, u y ^ 2 ∂gaussianVelocityMeasure ≤
      c ^ 2 * ∫ y : Vec n, (1 + ‖y‖) ^ 4 ∂gaussianVelocityMeasure := by
    rw [← integral_const_mul]
    refine integral_mono huL.integrable_sq (integrable_one_add_norm_pow_four.const_mul _)
      fun y => ?_
    calc u y ^ 2 = |u y| ^ 2 := (sq_abs _).symm
      _ ≤ (c * (1 + ‖y‖) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (huc y) 2
      _ = c ^ 2 * (1 + ‖y‖) ^ 4 := by ring
  calc _ ≤ (∫ y, u y ^ 2 ∂gaussianVelocityMeasure) * ∫ y, v y ^ 2 ∂gaussianVelocityMeasure :=
        sq_integral_mul_le huL hv
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (integral_nonneg fun y => sq_nonneg _)

/-! ### Fubini on `M(y) dx dy = dx ⊗ M(y) dy` -/

/-- `f ∈ 𝓗` for `f ∈ 𝒮_M`. -/
private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- For `g ∈ 𝒮_M`, the fiber `g(x, ·)` is in `L²(M dy)` for almost every `x`. -/
private theorem ae_memLp_fiber {g : Vec n × Vec n → ℝ} (hg : MemSM g) :
    ∀ᵐ x ∂torusVolume, MemLp (fun y => g (x, y)) 2 gaussianVelocityMeasure := by
  have h := (memLp_of_memSM hg).integrable_sq
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at h
  filter_upwards [h.prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq
    (hg.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2 hx

private theorem integrable_integral_fiber {g : Vec n × Vec n → ℝ}
    (hg : Integrable g gaussianPhaseMeasure) :
    Integrable (fun x => ∫ y, g (x, y) ∂gaussianVelocityMeasure) torusVolume := by
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at hg
  exact hg.integral_prod_left

private theorem integral_integral_fiber {g : Vec n × Vec n → ℝ}
    (hg : Integrable g gaussianPhaseMeasure) :
    ∫ x, (∫ y, g (x, y) ∂gaussianVelocityMeasure) ∂torusVolume =
      ∫ p, g p ∂gaussianPhaseMeasure := by
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at hg ⊢
  exact (integral_prod g hg).symm

/-! ### Measurability of the moment field -/

/-- `∂_v F(x, ·)(y) = DF(x, y)(0, v)`. -/
private theorem fderiv_fiber_snd_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun y' => F (x, y')) y v = fderiv ℝ F (x, y) (0, v) := by
  have h : HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
    hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  rw [h.fderiv]
  rfl

/-- `∂_v F(·, y)(x) = DF(x, y)(v, 0)`. -/
private theorem fderiv_fiber_fst_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun x' => F (x', y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  have h : HasFDerivAt (fun x' => F (x', y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
    hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  rw [h.fderiv]
  rfl

/-- `eq:T-decomposition` through the full derivative: `𝒯f = Df(b + y, −𝓑) + W f`. -/
private theorem transportOperator_eq_fderiv {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (p : Vec n × Vec n) :
    transportOperator b f p =
      fderiv ℝ f p (b p.1 + p.2, -transportCoeff b p) + transportWeight b p * f p := by
  obtain ⟨x, y⟩ := p
  have hd : DifferentiableAt ℝ f (x, y) := hf.differentiable one_ne_zero (x, y)
  rw [transportOperator_eq_decomposition hb hf (x, y)]
  dsimp only
  rw [real_inner_comm, inner_gradient_left, real_inner_comm _ (transportCoeff b (x, y)),
    inner_gradient_left, fderiv_fiber_fst_apply hd, fderiv_fiber_snd_apply hd]
  have e : ((b x + y, -transportCoeff b (x, y)) : Vec n × Vec n) =
      (b x + y, 0) - (0, transportCoeff b (x, y)) := by simp
  rw [e, map_sub]

/-- `𝒯f` is continuous on the phase space for `C¹` `b` and `f`. -/
private theorem continuous_transportOperator {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (transportOperator b f) := by
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hDb : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have hfc : Continuous f := hf.continuous
  have hbc : Continuous b := hb.continuous
  rw [show transportOperator b f = fun p => fderiv ℝ f p (b p.1 + p.2, -transportCoeff b p)
      + transportWeight b p * f p from funext (transportOperator_eq_fderiv hb hf)]
  simp only [transportWeight, transportCoeff]
  fun_prop

/-- The moment field `x ↦ ∫ y 𝒯f M dy` is a.e. strongly measurable on the cell. -/
private theorem aestronglyMeasurable_integral_transportOperator_smul {b : Vec n → Vec n}
    (hb : ContDiff ℝ 1 b) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    AEStronglyMeasurable (fun x => ∫ y, (transportOperator b f (x, y) * maxwellian y) • y)
      torusVolume := by
  have hc : Continuous fun p : Vec n × Vec n => (transportOperator b f p * maxwellian p.2) • p.2 :=
    ((continuous_transportOperator hb hf).mul
      (contDiff_maxwellian.continuous.comp continuous_snd)).smul continuous_snd
  exact (hc.aestronglyMeasurable (μ := torusVolume.prod volume)).integral_prod_right'

/-! ### The pointwise bound -/

/-- **The coordinates of the moment field** (l.2891–2898): at a position `x` where the fibers of
`f` and of its position derivatives are in `L²(M dy)`, Cauchy–Schwarz in `y` bounds the `i`-th
coordinate `Π(yᵢ 𝒯f)(x) = Σ_k Π(yᵢ (b_k + y_k) ∂_k f)(x) + Π(𝓑ᵢ f)(x)` of `∫ y 𝒯f M dy`. -/
private theorem sq_integral_coord_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_div : ∀ x, divergence b x = 0) {c : ℝ}
    (hu : ∀ x y : Vec n, ∀ i k : Fin n, |y i * (b x k + y k)| ≤ c * (1 + ‖y‖) ^ 2)
    (hw : ∀ x y : Vec n, ∀ i : Fin n, |transportCoeff b (x, y) i| ≤ c * (1 + ‖y‖) ^ 2)
    {f : Vec n × Vec n → ℝ} (hf : MemSM f) {x : Vec n}
    (h0 : MemLp (fun y => f (x, y)) 2 gaussianVelocityMeasure)
    (hk : ∀ k, MemLp (fun y => positionPartial k f (x, y)) 2 gaussianVelocityMeasure)
    (i : Fin n) :
    ((∫ y, (transportOperator b f (x, y) * maxwellian y) • y) i) ^ 2 ≤
      (2 * n + 2) * (c ^ 2 * ∫ y : Vec n, (1 + ‖y‖) ^ 4 ∂gaussianVelocityMeasure) *
        (∑ k, ∫ y, positionPartial k f (x, y) ^ 2 ∂gaussianVelocityMeasure
          + ∫ y, f (x, y) ^ 2 ∂gaussianVelocityMeasure) := by
  set ν : Measure (Vec n) := gaussianVelocityMeasure
  set K : ℝ := c ^ 2 * ∫ y, (1 + ‖y‖) ^ 4 ∂ν
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have huc (k : Fin n) : Continuous fun y : Vec n => y i * (b x k + y k) := by fun_prop
  have hwc : Continuous fun y : Vec n => transportCoeff b (x, y) i := by
    simp only [transportCoeff]
    fun_prop
  have hint (k : Fin n) : Integrable (fun y => y i * (b x k + y k) * positionPartial k f (x, y))
      ν :=
    (memLp_of_abs_le (huc k) fun y => hu x y i k).integrable_mul (hk k)
  -- The coordinate as a sum of fiber pairings.
  have hcoord : (∫ y, (transportOperator b f (x, y) * maxwellian y) • y) i =
      ∑ k, (∫ y, y i * (b x k + y k) * positionPartial k f (x, y) ∂ν) +
        ∫ y, transportCoeff b (x, y) i * f (x, y) ∂ν := by
    rw [integral_mul_maxwellian_smul_apply
      (fun j => integrable_coord_mul_transportOperator hb1 hf j x) i]
    calc (∫ y, y i * transportOperator b f (x, y) * maxwellian y)
        = maxwellianProjection (fun p => p.2 i * transportOperator b f p) x := rfl
      _ = _ := maxwellianProjection_coord_mul_transportOperator_eq_add hb hb_div hf i x
      _ = (∫ y, y i * ⟪b x + y, ∇ (fun x' => f (x', y)) x⟫ ∂ν) +
          ∫ y, transportCoeff b (x, y) i * f (x, y) ∂ν := by
        rw [maxwellianProjection_eq_integral_gaussianVelocityMeasure,
          maxwellianProjection_eq_integral_gaussianVelocityMeasure]
      _ = _ := by
        congr 1
        rw [← integral_finsetSum _ fun k _ => hint k]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [inner_eq_sum_mul, gradient_apply_eq_fderiv, Finset.mul_sum, PiLp.add_apply,
          positionPartial]
        exact Finset.sum_congr rfl fun k _ => by ring
  -- Cauchy–Schwarz in `y` for each pairing.
  have ha (k : Fin n) : (∫ y, y i * (b x k + y k) * positionPartial k f (x, y) ∂ν) ^ 2 ≤
      K * ∫ y, positionPartial k f (x, y) ^ 2 ∂ν :=
    sq_integral_mul_le_of_abs_le (huc k) (fun y => hu x y i k) (hk k)
  have hs : (∫ y, transportCoeff b (x, y) i * f (x, y) ∂ν) ^ 2 ≤ K * ∫ y, f (x, y) ^ 2 ∂ν :=
    sq_integral_mul_le_of_abs_le hwc (fun y => hw x y i) h0
  -- Collecting the terms.
  set a : Fin n → ℝ := fun k => ∫ y, y i * (b x k + y k) * positionPartial k f (x, y) ∂ν
  set s : ℝ := ∫ y, transportCoeff b (x, y) i * f (x, y) ∂ν
  set P : Fin n → ℝ := fun k => ∫ y, positionPartial k f (x, y) ^ 2 ∂ν
  set P₀ : ℝ := ∫ y, f (x, y) ^ 2 ∂ν
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg c)
    (integral_nonneg fun y => by positivity)
  have hP0 : 0 ≤ ∑ k, P k := Finset.sum_nonneg fun k _ => integral_nonneg fun y => sq_nonneg _
  have hP₀0 : 0 ≤ P₀ := integral_nonneg fun y => sq_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsum : (∑ k, a k) ^ 2 ≤ n * (K * ∑ k, P k) := by
    have h₁ : (∑ k, a k) ^ 2 ≤ (Finset.univ : Finset (Fin n)).card * ∑ k, a k ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h₂ : ∑ k, a k ^ 2 ≤ K * ∑ k, P k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => ha k
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hn0)
  rw [hcoord]
  nlinarith [sq_nonneg (∑ k, a k - s), mul_nonneg (mul_nonneg hn0 hK0) hP₀0,
    mul_nonneg hK0 hP0]

/-- **The transport moment bound** (graph node `lem:stationary-flux-defect-estimate#transport-term`;
`main-ndim-projection.tex` l.2896–2910, the source's `r` being any `f ∈ 𝒮_M`): for a smooth
`ℤⁿ`-periodic incompressible `b` there is a constant `C_b ≥ 0`, depending only on `n` and the sup
norms of `b` and `D_x b`, such that `‖∫ y 𝒯f M dy‖_{L²} ≤ C_b (‖∇ₓf‖_𝓗 + ‖f‖_𝓗)` for every
`f ∈ 𝒮_M`. Here `‖∇ₓf‖²_𝓗 = Σ_k ∫ (∂_{x_k} f)² M dx dy` and `‖f‖²_𝓗 = ∫ f² M dx dy`. The
coefficients `yᵢ (b + y)` and `𝓑ᵢ` of `Π(yᵢ 𝒯f)` have `L²(M dy)` norms bounded uniformly in `x`
(l.2896–2897), and Cauchy–Schwarz in `y` and integration in `x` give the bound (l.2897–2898). -/
theorem torusL2Norm_integral_transportOperator_smul_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec n × Vec n → ℝ, MemSM f →
      torusL2Norm (fun x => ∫ y, (transportOperator b f (x, y) * maxwellian y) • y) ≤
        ENNReal.ofReal (C * (Real.sqrt (∑ k, ∫ p, positionPartial k f p ^ 2 ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, f p ^ 2 ∂gaussianPhaseMeasure))) := by
  -- The sup norms of `b` and `D_x b`, and the bound `c (1 + |y|)²` on the coefficients.
  obtain ⟨Cb, hCb⟩ := hb_per.exists_norm_le hb.continuous
  obtain ⟨Cd, hCd⟩ := hb_per.isPeriodic_fderiv.exists_norm_le (hb.continuous_fderiv (by simp))
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0)
  set c : ℝ := (1 + Cb) * (1 + Cd) with hc
  have hlin (x y : Vec n) : ‖b x‖ + ‖y‖ ≤ (1 + Cb) * (1 + ‖y‖) := by
    nlinarith [hCb x, norm_nonneg y]
  have hy1 (y : Vec n) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hu (x y : Vec n) (i k : Fin n) : |y i * (b x k + y k)| ≤ c * (1 + ‖y‖) ^ 2 := by
    have hyi : |y i| ≤ 1 + ‖y‖ := by
      have h : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
      linarith
    have hbk : |b x k + y k| ≤ (1 + Cb) * (1 + ‖y‖) := by
      have h₁ : |b x k| ≤ ‖b x‖ := by simpa using PiLp.norm_apply_le (b x) k
      have h₂ : |y k| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y k
      exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (hlin x y))
    rw [abs_mul]
    calc |y i| * |b x k + y k| ≤ (1 + ‖y‖) * ((1 + Cb) * (1 + ‖y‖)) :=
          mul_le_mul hyi hbk (abs_nonneg _) (by positivity)
      _ = (1 + Cb) * 1 * (1 + ‖y‖) ^ 2 := by ring
      _ ≤ c * (1 + ‖y‖) ^ 2 := by
          rw [hc]
          gcongr
          linarith
  have hw (x y : Vec n) (i : Fin n) : |transportCoeff b (x, y) i| ≤ c * (1 + ‖y‖) ^ 2 := by
    calc |transportCoeff b (x, y) i| ≤ ‖transportCoeff b (x, y)‖ := by
          simpa using PiLp.norm_apply_le (transportCoeff b (x, y)) i
      _ ≤ ‖fderiv ℝ b x‖ * ‖b x + y‖ := (fderiv ℝ b x).le_opNorm _
      _ ≤ (1 + Cd) * ((1 + Cb) * (1 + ‖y‖)) := by
          gcongr
          · linarith [hCd x]
          · exact (norm_add_le _ _).trans (hlin x y)
      _ = c * (1 + ‖y‖) * 1 := by ring
      _ ≤ c * (1 + ‖y‖) * (1 + ‖y‖) := by
          gcongr
          exact hy1 y
      _ = c * (1 + ‖y‖) ^ 2 := by ring
  set K' : ℝ := n * ((2 * n + 2) * (c ^ 2 * ∫ y : Vec n, (1 + ‖y‖) ^ 4 ∂gaussianVelocityMeasure))
    with hK'
  have hK'0 : 0 ≤ K' :=
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg c) (integral_nonneg fun y => by positivity)))
  refine ⟨Real.sqrt K', Real.sqrt_nonneg _, fun f hf => ?_⟩
  set V : Vec n → Vec n := fun x => ∫ y, (transportOperator b f (x, y) * maxwellian y) • y
  set A : ℝ := ∑ k, ∫ p, positionPartial k f p ^ 2 ∂gaussianPhaseMeasure
  set B : ℝ := ∫ p, f p ^ 2 ∂gaussianPhaseMeasure
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => integral_nonneg fun p => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun p => sq_nonneg _
  -- The fiber second moments `Q(x) = Σ_k Π((∂_k f)²)(x) + Π(f²)(x)` and their integral.
  set Q : Vec n → ℝ := fun x => ∑ k, ∫ y, positionPartial k f (x, y) ^ 2 ∂gaussianVelocityMeasure
      + ∫ y, f (x, y) ^ 2 ∂gaussianVelocityMeasure with hQ_def
  have hsq (k : Fin n) : Integrable (fun p => positionPartial k f p ^ 2) gaussianPhaseMeasure :=
    (memLp_of_memSM (memSM_positionPartial hf k)).integrable_sq
  have hsq₀ : Integrable (fun p => f p ^ 2) gaussianPhaseMeasure :=
    (memLp_of_memSM hf).integrable_sq
  have hQint₁ : Integrable (fun x => ∑ k, ∫ y, positionPartial k f (x, y) ^ 2
      ∂gaussianVelocityMeasure) torusVolume :=
    integrable_finsetSum _ fun k _ => integrable_integral_fiber (hsq k)
  have hQint : Integrable Q torusVolume := hQint₁.add (integrable_integral_fiber hsq₀)
  have hQeq : ∫ x, Q x ∂torusVolume = A + B := by
    rw [hQ_def, integral_add hQint₁ (integrable_integral_fiber hsq₀),
      integral_finsetSum _ fun k _ => integrable_integral_fiber (hsq k),
      integral_integral_fiber hsq₀]
    exact congrArg (· + B) (Finset.sum_congr rfl fun k _ => integral_integral_fiber (hsq k))
  -- The pointwise bound, at almost every position.
  have hbound : ∀ᵐ x ∂torusVolume, ‖V x‖ ^ 2 ≤ K' * Q x := by
    filter_upwards [ae_memLp_fiber hf,
      ae_all_iff.2 fun k => ae_memLp_fiber (memSM_positionPartial hf k)] with x h0 hk
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (V x i) ^ 2
        ≤ ∑ _i : Fin n, (2 * n + 2) *
            (c ^ 2 * ∫ y : Vec n, (1 + ‖y‖) ^ 4 ∂gaussianVelocityMeasure) * Q x :=
          Finset.sum_le_sum fun i _ => sq_integral_coord_le hb hb_div hu hw hf h0 hk i
      _ = K' * Q x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK']
          ring
  -- The moment field is in `L²(𝕋ⁿ)`, and its norm is bounded.
  have hV : AEStronglyMeasurable V torusVolume :=
    aestronglyMeasurable_integral_transportOperator_smul (hb.of_le (by simp)) (hf.1.of_le (by simp))
  have hV2 : Integrable (fun x => ‖V x‖ ^ 2) torusVolume :=
    (hQint.const_mul K').mono' (hV.norm.pow 2) (hbound.mono fun x hx => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hx)
  have hVL : MemLp V 2 torusVolume := (memLp_two_iff_integrable_sq_norm hV).2 hV2
  have hle : ∫ x, ‖V x‖ ^ 2 ∂torusVolume ≤ K' * (A + B) := by
    rw [← hQeq, ← integral_const_mul]
    exact integral_mono_ae hV2 (hQint.const_mul K') hbound
  have ht : (eLpNorm V 2 torusVolume).toReal ≤ Real.sqrt K' * (Real.sqrt A + Real.sqrt B) := by
    calc (eLpNorm V 2 torusVolume).toReal ≤ |(eLpNorm V 2 torusVolume).toReal| := le_abs_self _
      _ ≤ Real.sqrt (K' * (A + B)) := Real.abs_le_sqrt (by rw [toReal_eLpNorm_sq hVL]; exact hle)
      _ = Real.sqrt K' * Real.sqrt (A + B) := Real.sqrt_mul hK'0 _
      _ ≤ Real.sqrt K' * (Real.sqrt A + Real.sqrt B) :=
          mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt hA0 hB0) (Real.sqrt_nonneg _)
  calc torusL2Norm V = eLpNorm V 2 torusVolume := rfl
    _ = ENNReal.ofReal (eLpNorm V 2 torusVolume).toReal :=
        (ENNReal.ofReal_toReal hVL.eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal (Real.sqrt K' * (Real.sqrt A + Real.sqrt B)) := ENNReal.ofReal_le_ofReal ht

end StationaryKFP
