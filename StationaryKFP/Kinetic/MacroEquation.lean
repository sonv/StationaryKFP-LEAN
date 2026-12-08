/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import StationaryKFP.Approximation.SpatialTransport
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Approximation.TransportMoments
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.IntegrationByParts
import StationaryKFP.Gaussian.ParametricIntegral
import StationaryKFP.Kinetic.FiberDomination
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Macroscopic.StationaryFlux

/-!
# The projected equation `𝓛_ε q = −∇ₓ·𝒟_ε`

Step 1 (Macroscopic equation) of the proof of `lem:basic-stationary-macro-micro` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:basic-stationary-macro-micro#macro-equation`, proof l.2325–2343, statement
`eq:basic-Leps-q-flux-defect` l.2339–2343). Let `h ∈ 𝒮_M` solve the first equation
`𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` (l.2101–2108) with `ΠR = 0`, and split
`h = q + r` with `q = Πh` and `r = (I − Π)h`, as in `eq:flux-defect` (l.2117–2125). Then:

- `maxwellianProjection_transportOperator_eq_zero`: `Π𝒯h = 0` (l.2326–2328). Apply `Π` to the
  equation and use `ΠLh = 0` (graph node `sec:approximation#Pi-L-zero`, l.1165–1166) and
  `ΠR = 0`.
- `integral_sub_maxwellianProjection_mul_maxwellian_smul`: `∫ y h M dy = ∫ y r M dy`
  (l.2329–2330), since `∫ y M dy = 0` (graph node `ext:gaussian-moments`) and `q` does not depend
  on `y`. This holds for every `h`.
- `inner_gradient_maxwellianProjection_add_divergence_eq_zero`:
  `0 = Π𝒯h = ∇ₓ·(bq + ∫ y r M dy) = b·∇ₓq + ∇ₓ·∫ y r M dy` (l.2331–2338). The divergence
  formula is `eq:T-projection` (graph node `lem:T-structure#polynomial-moment`, l.1210–1215),
  and the last equality uses `∇ₓ·b = 0` (`asm:standing-b`).
- `stationaryCorrectedOperator_maxwellianProjection`: `𝓛_ε q = −∇ₓ·𝒟_ε`
  (`eq:basic-Leps-q-flux-defect`, l.2339–2343), by the definitions of `𝓛_ε` and `𝒟_ε`. Here
  `𝓛_ε` is `stationaryCorrectedOperator`, the divergence form `∇ₓ·(Fw) − εΔₓw` of `eq:Leps-def`
  (l.686–692) with `F = b − εc` (l.155–165), and `𝒟_ε` is `fluxDefect` (`eq:flux-defect`).
  The kinetic flux is `∫ (b + y) h M dy = bq + ∫ y r M dy`, the corrected flux of `q` is
  `Fq − ε∇ₓq`, and `𝒟_ε` is their difference (l.2126–2130), so
  `𝓛_ε q = ∇ₓ·(Fq − ε∇ₓq) = ∇ₓ·(bq + ∫ y r M dy) − ∇ₓ·𝒟_ε = −∇ₓ·𝒟_ε`.

None of the statements needs `ε > 0`, `R ∈ 𝒮_M` or the mass condition of
`eq:stationary-pair-hypotheses`: they hold for every real `ε` and every function `R` with
`ΠR = 0` (for `ε = 0` the equation reads `𝒯h = 0`, since `0⁻¹ = 0` in Lean).

The integrations by parts, `x`-differentiations and velocity moment pairings of the step are
those that l.2135–2136 calls classical for `h ∈ 𝒮_M`. They are justified by the fiber domination
`MemSM.exists_iteratedFDeriv_le`: `h` and its first two derivatives are bounded, uniformly in
`x`, by a function `G(y)` with Gaussian moments of every order. Hence the fibers `𝒯h(x, ·) M`,
`Lh(x, ·) M` and `y h(x, ·) M` are integrable for every `x`, `ΠLh = 0` applies at every `x`, and
`x ↦ ∫ y h(x, y) M(y) dy` is differentiated under the integral sign
(`hasFDerivAt_integral_mul_maxwellian`).
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Partial derivatives through the Fréchet derivative -/

/-- The derivative of `x' ↦ F(x', y)` is the derivative of `F` in the `x`-directions. -/
private theorem hasFDerivAt_fiber_fst {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) :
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
private theorem fderiv_fiber_fst_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun x' => F (x', y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  rw [(hasFDerivAt_fiber_fst hF).fderiv]
  rfl

/-- `∂_v F(x, ·)(y) = DF(x, y)(0, v)`. -/
private theorem fderiv_fiber_snd_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun y' => F (x, y')) y v = fderiv ℝ F (x, y) (0, v) := by
  rw [(hasFDerivAt_fiber_snd hF).fderiv]
  rfl

/-- `v·∇_x F(x, y) = DF(x, y)(v, 0)`. -/
private theorem inner_gradient_fiber_fst {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    ⟪v, ∇ (fun x' => F (x', y)) x⟫ = fderiv ℝ F (x, y) (v, 0) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fiber_fst_apply hF]

/-- `v·∇_y F(x, y) = DF(x, y)(0, v)`. -/
private theorem inner_gradient_fiber_snd {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    ⟪v, ∇ (fun y' => F (x, y')) y⟫ = fderiv ℝ F (x, y) (0, v) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fiber_snd_apply hF]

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

/-- `𝒯f = Df(b + y, −𝓑) + Wf`, the decomposition `eq:T-decomposition` in terms of `Df`. -/
private theorem transportOperator_eq_fderiv {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (x y : Vec n) :
    transportOperator b f (x, y) =
      fderiv ℝ f (x, y) (b x + y, -transportCoeff b (x, y))
        + transportWeight b (x, y) * f (x, y) := by
  have hd : DifferentiableAt ℝ f (x, y) := hf.differentiable one_ne_zero (x, y)
  have hv : ((b x + y, -transportCoeff b (x, y)) : Vec n × Vec n) =
      (b x + y, 0) - (0, transportCoeff b (x, y)) := by
    ext <;> simp
  rw [transportOperator_eq_decomposition hb hf (x, y), inner_gradient_fiber_fst hd,
    inner_gradient_fiber_snd hd, hv, map_sub]

/-- The components of the gradient are the partial derivatives. -/
private theorem gradient_apply_eq_fderiv (g : Vec n → ℝ) (y : Vec n) (i : Fin n) :
    (∇ g y) i = fderiv ℝ g y (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private theorem inner_eq_sum_mul (u v : Vec n) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

/-- `(Lg) c = Σᵢ (∂ᵢ∂ᵢg c − yᵢ ∂ᵢg c)` for a function `g` of `y` and a scalar `c`. -/
private theorem ornsteinUhlenbeck_fiber_mul_eq_sum (g : Vec n → ℝ) (y : Vec n) (c : ℝ) :
    (Δ g y - ⟪y, ∇ g y⟫) * c =
      ∑ i, (fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * c
        - y i * fderiv ℝ g y (EuclideanSpace.single i 1) * c) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin n) ℝ), inner_eq_sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, gradient_apply_eq_fderiv]
  ring

/-! ## Gaussian domination of the fibers -/

/-- `‖D(Df)‖ = ‖D²f‖`. -/
private theorem norm_fderiv_fderiv_eq {f : Vec n × Vec n → ℝ} (p : Vec n × Vec n) :
    ‖fderiv ℝ (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- A single dominating function for `h`, `Dh` and `D²h`, for `h ∈ 𝒮_M`. -/
private theorem exists_dominating {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    ∃ G : Vec n → ℝ, (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
      ∀ x y, |h (x, y)| ≤ G y ∧ ‖fderiv ℝ h (x, y)‖ ≤ G y ∧
        ‖fderiv ℝ (fderiv ℝ h) (x, y)‖ ≤ G y := by
  obtain ⟨G₀, hG₀, hhG₀⟩ := hh.exists_iteratedFDeriv_le 0
  obtain ⟨G₁, hG₁, hhG₁⟩ := hh.exists_iteratedFDeriv_le 1
  obtain ⟨G₂, hG₂, hhG₂⟩ := hh.exists_iteratedFDeriv_le 2
  have h₀ (x y : Vec n) : |h (x, y)| ≤ G₀ y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hhG₀ x y
  have h₁ (x y : Vec n) : ‖fderiv ℝ h (x, y)‖ ≤ G₁ y := by
    simpa only [norm_iteratedFDeriv_one] using hhG₁ x y
  have h₂ (x y : Vec n) : ‖fderiv ℝ (fderiv ℝ h) (x, y)‖ ≤ G₂ y := by
    rw [norm_fderiv_fderiv_eq]
    exact hhG₂ x y
  have n₀ (y : Vec n) : 0 ≤ G₀ y := (norm_nonneg _).trans (hhG₀ 0 y)
  have n₁ (y : Vec n) : 0 ≤ G₁ y := (norm_nonneg _).trans (hhG₁ 0 y)
  have n₂ (y : Vec n) : 0 ≤ G₂ y := (norm_nonneg _).trans (hhG₂ 0 y)
  refine ⟨fun y => G₀ y + G₁ y + G₂ y, fun N => (((hG₀ N).add (hG₁ N)).add (hG₂ N)).congr
    (ae_of_all _ fun y => ?_), fun x y => ⟨?_, ?_, ?_⟩⟩
  · simp only [Pi.add_apply]
    ring
  · linarith [h₀ x y, n₁ y, n₂ y]
  · linarith [h₁ x y, n₀ y, n₂ y]
  · linarith [h₂ x y, n₀ y, n₁ y]

/-- A continuous function bounded by `C (1 + |y|)^N G(y)` is integrable against `M`, when
`(1 + |y|)^N G M` is integrable. -/
private theorem integrable_mul_maxwellian_of_le {G u : Vec n → ℝ} {C : ℝ} {N : ℕ}
    (hG : Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) (hu : Continuous u)
    (hle : ∀ y, |u y| ≤ C * ((1 + ‖y‖) ^ N * G y)) :
    Integrable fun y => u y * maxwellian y := by
  refine (hG.const_mul C).mono' (hu.mul contDiff_maxwellian.continuous).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (maxwellian_pos y)]
  calc |u y| * maxwellian y ≤ C * ((1 + ‖y‖) ^ N * G y) * maxwellian y :=
        mul_le_mul_of_nonneg_right (hle y) (maxwellian_pos y).le
    _ = C * ((1 + ‖y‖) ^ N * G y * maxwellian y) := by ring

/-! ## `ΠLh = 0` and `Π𝒯h = 0` -/

/-- **`ΠLh = 0` on `𝒮_M`**: for `h ∈ 𝒮_M` and every `x`, the fiber `y ↦ Lh(x, y) M(y)` is
integrable and `ΠLh(x) = 0`; the integrations by parts of `sec:approximation#Pi-L-zero` are
justified by the fiber domination of `𝒮_M` (l.2135–2136). -/
private theorem integrable_ornsteinUhlenbeck_fiber {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (x : Vec n) :
    Integrable (fun y => ornsteinUhlenbeck h (x, y) * maxwellian y) ∧
      maxwellianProjection (ornsteinUhlenbeck h) x = 0 := by
  obtain ⟨G, hG, hhG⟩ := exists_dominating hh
  have hs := hh.1
  have hD : ContDiff ℝ ∞ (fderiv ℝ h) := (contDiff_infty_iff_fderiv.1 hs).2
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) := (contDiff_infty_iff_fderiv.1 hD).2
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  have hf2 : ContDiff ℝ 2 h := hs.of_le (by simp)
  have hemb : Continuous fun y : Vec n => (x, y) := continuous_const.prodMk continuous_id
  have he (i : Fin n) : ‖((0 : Vec n), EuclideanSpace.single i (1 : ℝ))‖ = 1 := by simp
  -- The first derivatives `∂ᵢ h(x, ·)`.
  have c₁ (i : Fin n) : Continuous fun y => fderiv ℝ h (x, y) (0, EuclideanSpace.single i 1) :=
    (hD.continuous.comp hemb).clm_apply continuous_const
  have b₁ (i : Fin n) (y : Vec n) :
      |fderiv ℝ h (x, y) (0, EuclideanSpace.single i 1)| ≤ G y := by
    have hle := (fderiv ℝ h (x, y)).le_opNorm (0, EuclideanSpace.single i 1)
    rw [he, mul_one, Real.norm_eq_abs] at hle
    exact hle.trans (hhG x y).2.1
  have hf₁ (i : Fin n) : Integrable fun y =>
      fderiv ℝ (fun y' => h (x, y')) y (EuclideanSpace.single i 1) * maxwellian y :=
    (integrable_mul_maxwellian_of_le (C := 1) (hG 0) (c₁ i) fun y => by
      simpa using b₁ i y).congr (ae_of_all _ fun y => by
        simp only
        rw [fderiv_fiber_snd_apply (hd _)])
  -- The coordinate weights `yᵢ ∂ᵢ h(x, ·)`.
  have hyf (i : Fin n) : Integrable fun y =>
      y i * fderiv ℝ (fun y' => h (x, y')) y (EuclideanSpace.single i 1) * maxwellian y := by
    have hc : Continuous fun y : Vec n =>
        y i * fderiv ℝ h (x, y) (0, EuclideanSpace.single i 1) :=
      (by fun_prop : Continuous fun y : Vec n => y i).mul (c₁ i)
    refine (integrable_mul_maxwellian_of_le (C := 1) (N := 1) (hG 1) hc fun y => ?_).congr
      (ae_of_all _ fun y => by
        simp only
        rw [fderiv_fiber_snd_apply (hd _)])
    have hyi : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
    rw [abs_mul, one_mul, pow_one]
    exact mul_le_mul (hyi.trans (le_add_of_nonneg_left zero_le_one)) (b₁ i y) (abs_nonneg _)
      (by positivity)
  -- The second derivatives `∂ᵢ∂ᵢ h(x, ·)`.
  have c₂ (i : Fin n) : Continuous fun y => fderiv ℝ (fderiv ℝ h) (x, y)
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) :=
    ((hDD.continuous.comp hemb).clm_apply continuous_const).clm_apply continuous_const
  have b₂ (i : Fin n) (y : Vec n) : |fderiv ℝ (fderiv ℝ h) (x, y)
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)| ≤ G y := by
    have hle := (fderiv ℝ (fderiv ℝ h) (x, y)).le_opNorm₂ (0, EuclideanSpace.single i 1)
      (0, EuclideanSpace.single i 1)
    rw [he, mul_one, mul_one, Real.norm_eq_abs] at hle
    exact hle.trans (hhG x y).2.2
  have hf₂ (i : Fin n) : Integrable fun y => fderiv ℝ (fderiv ℝ fun y' => h (x, y')) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * maxwellian y :=
    (integrable_mul_maxwellian_of_le (C := 1) (hG 0) (c₂ i) fun y => by
      simpa using b₂ i y).congr (ae_of_all _ fun y => by
        simp only
        rw [fderiv_fderiv_fiber_snd hf2])
  refine ⟨(integrable_finsetSum _ fun i _ => (hf₂ i).sub (hyf i)).congr
    (ae_of_all _ fun y => (ornsteinUhlenbeck_fiber_mul_eq_sum _ y _).symm),
    maxwellianProjection_ornsteinUhlenbeck (hf2.comp (contDiff_const.prodMk contDiff_id)) hf₂
      hyf hf₁⟩

/-- For `h ∈ 𝒮_M` and every `x`, the fiber `y ↦ 𝒯h(x, y) M(y)` is integrable: by
`eq:T-decomposition`, `|𝒯h(x, y)| ≤ (1 + |b(x)|)(1 + |D_x b(x)|)(1 + |y|)² G(y)`. -/
private theorem integrable_transportOperator_fiber {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {h : Vec n × Vec n → ℝ} (hh : MemSM h) (x : Vec n) :
    Integrable fun y => transportOperator b h (x, y) * maxwellian y := by
  obtain ⟨G, hG, hhG⟩ := exists_dominating hh
  have hT (y : Vec n) := transportOperator_eq_fderiv (hb.of_le (by simp)) (hh.1.of_le (by simp)) x y
  have hemb : Continuous fun y : Vec n => (x, y) := continuous_const.prodMk continuous_id
  have hshift : Continuous fun y : Vec n => b x + y := continuous_const.add continuous_id
  have hBc : Continuous fun y => transportCoeff b (x, y) :=
    (fderiv ℝ b x).continuous.comp hshift
  have hcont : Continuous fun y => transportOperator b h (x, y) := by
    simp only [hT]
    exact (((hh.1.continuous_fderiv (by simp)).comp hemb).clm_apply
      (hshift.prodMk hBc.neg)).add
      ((continuous_id.inner hBc).mul (hh.1.continuous.comp hemb))
  refine integrable_mul_maxwellian_of_le (C := (1 + ‖b x‖) * (1 + ‖fderiv ℝ b x‖)) (N := 2)
    (hG 2) hcont fun y => ?_
  have ha : 0 ≤ ‖b x‖ := norm_nonneg _
  have hd : 0 ≤ ‖fderiv ℝ b x‖ := norm_nonneg _
  have ht : 0 ≤ ‖y‖ := norm_nonneg _
  have hG0 : 0 ≤ G y := (abs_nonneg _).trans (hhG x y).1
  have hby : ‖b x + y‖ ≤ ‖b x‖ + ‖y‖ := norm_add_le _ _
  have hB : ‖transportCoeff b (x, y)‖ ≤ ‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖) :=
    ((fderiv ℝ b x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hby hd)
  have hv : ‖((b x + y, -transportCoeff b (x, y)) : Vec n × Vec n)‖ ≤
      (‖b x‖ + ‖y‖) + ‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖) := by
    rw [Prod.norm_mk, norm_neg]
    exact max_le (hby.trans (le_add_of_nonneg_right (by positivity)))
      (hB.trans (le_add_of_nonneg_left (by positivity)))
  have hW : |transportWeight b (x, y)| ≤ ‖y‖ * (‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hB ht)
  have h1 : |fderiv ℝ h (x, y) (b x + y, -transportCoeff b (x, y))| ≤
      G y * ((‖b x‖ + ‖y‖) + ‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖)) := by
    have hle := (fderiv ℝ h (x, y)).le_opNorm (b x + y, -transportCoeff b (x, y))
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (mul_le_mul (hhG x y).2.1 hv (norm_nonneg _) hG0)
  have h2 : |transportWeight b (x, y) * h (x, y)| ≤
      ‖y‖ * (‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖)) * G y := by
    rw [abs_mul]
    exact mul_le_mul hW (hhG x y).1 (abs_nonneg _) (by positivity)
  have e1 : ‖b x‖ + ‖y‖ ≤ (1 + ‖b x‖) * (1 + ‖y‖) := by nlinarith
  have e2 : 1 + ‖fderiv ℝ b x‖ + ‖y‖ * ‖fderiv ℝ b x‖ ≤ (1 + ‖fderiv ℝ b x‖) * (1 + ‖y‖) := by
    nlinarith
  rw [hT]
  calc |fderiv ℝ h (x, y) (b x + y, -transportCoeff b (x, y))
        + transportWeight b (x, y) * h (x, y)|
      ≤ G y * ((‖b x‖ + ‖y‖) + ‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖))
          + ‖y‖ * (‖fderiv ℝ b x‖ * (‖b x‖ + ‖y‖)) * G y :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = (‖b x‖ + ‖y‖) * (1 + ‖fderiv ℝ b x‖ + ‖y‖ * ‖fderiv ℝ b x‖) * G y := by ring
    _ ≤ ((1 + ‖b x‖) * (1 + ‖y‖)) * ((1 + ‖fderiv ℝ b x‖) * (1 + ‖y‖)) * G y := by
        gcongr
    _ = (1 + ‖b x‖) * (1 + ‖fderiv ℝ b x‖) * ((1 + ‖y‖) ^ 2 * G y) := by ring

/-- **`Π𝒯h = 0`** (graph node `lem:basic-stationary-macro-micro#macro-equation`,
`main-ndim-projection.tex` l.2326–2328). If `h ∈ 𝒮_M` solves the first equation
`𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` (l.2101–2108) and `ΠR = 0`, then
`Π𝒯h = 0`: apply `Π` to the equation and use `ΠLh = 0` (graph node
`sec:approximation#Pi-L-zero`, l.1165–1166) and `ΠR = 0`. The integrations by parts and velocity
moment pairings are justified because `h ∈ 𝒮_M` (l.2135–2136). The identity holds for every real
`ε` and every function `R`. -/
theorem maxwellianProjection_transportOperator_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} {h R : Vec n × Vec n → ℝ} (hh : MemSM h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (hR : ∀ x, maxwellianProjection R x = 0) (x : Vec n) :
    maxwellianProjection (transportOperator b h) x = 0 := by
  obtain ⟨hLint, hPL⟩ := integrable_ornsteinUhlenbeck_fiber hh x
  have hTint := integrable_transportOperator_fiber hb hh x
  have key : (fun y => ε * (R (x, y) * maxwellian y)) = fun y =>
      ε⁻¹ * (ornsteinUhlenbeck h (x, y) * maxwellian y)
        - transportOperator b h (x, y) * maxwellian y := by
    funext y
    linear_combination (maxwellian y) * heq (x, y)
  have hint := congrArg (fun F : Vec n → ℝ => ∫ y, F y) key
  rw [integral_const_mul, integral_sub (hLint.const_mul _) hTint, integral_const_mul] at hint
  have hR' : ∫ y, R (x, y) * maxwellian y = 0 := hR x
  have hPL' : ∫ y, ornsteinUhlenbeck h (x, y) * maxwellian y = 0 := hPL
  rw [hR', hPL', mul_zero, mul_zero, zero_sub, zero_eq_neg] at hint
  exact hint

/-! ## The first velocity moment of `r = (I − Π)h` -/

/-- The vector first moment `y M(y)` of the standard Gaussian is integrable. -/
private theorem integrable_maxwellian_smul_self : Integrable fun y : Vec n => maxwellian y • y := by
  refine (integrable_one_add_norm_pow_mul_maxwellian (n := n) 1).mono'
    (contDiff_maxwellian.continuous.smul continuous_id).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hM := maxwellian_pos y
  rw [norm_smul, Real.norm_of_nonneg hM.le, pow_one]
  nlinarith [norm_nonneg y]

/-- **`∫ y h M dy = ∫ y r M dy`** (graph node `lem:basic-stationary-macro-micro#macro-equation`,
`main-ndim-projection.tex` l.2329–2330): since `q = Πh` does not depend on `y` and
`∫ y M dy = 0` (graph node `ext:gaussian-moments`), the first velocity moment of `h` is that of
`r = (I − Π)h = h − q`. The identity holds for every `h`: when `y ↦ y h(x, y) M(y)` is not
integrable, neither is `y ↦ y r(x, y) M(y)`, and both Bochner integrals vanish. -/
theorem integral_sub_maxwellianProjection_mul_maxwellian_smul (h : Vec n × Vec n → ℝ)
    (x : Vec n) :
    ∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y =
      ∫ y, (h (x, y) * maxwellian y) • y := by
  have hM : Integrable fun y : Vec n => maxwellianProjection h x • (maxwellian y • y) :=
    integrable_maxwellian_smul_self.fun_smul _
  have hsplit (y : Vec n) : ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y =
      (h (x, y) * maxwellian y) • y - maxwellianProjection h x • (maxwellian y • y) := by
    rw [smul_smul, ← sub_smul, sub_mul]
  by_cases hI : Integrable fun y => (h (x, y) * maxwellian y) • y
  · simp only [hsplit]
    rw [integral_sub hI hM, integral_smul, integral_maxwellian_smul_eq_zero, smul_zero, sub_zero]
  · have hI' : ¬Integrable fun y => ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y :=
      fun h' => hI ((h'.add hM).congr (ae_of_all _ fun y => by
        simp only [hsplit, Pi.add_apply, sub_add_cancel]))
    rw [integral_undef hI, integral_undef hI']

/-! ## The divergence of the kinetic flux -/

/-- The divergence is additive: `∇·(F + G) = ∇·F + ∇·G`. -/
private theorem divergence_add {F G : Vec n → Vec n} {x : Vec n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y + G y) x = divergence F x + divergence G x := by
  simp only [divergence, fderiv_fun_add hF hG, add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- The product rule `∇·(u F) = ∇u·F + u ∇·F` for the divergence. -/
private theorem divergence_smul_eq {u : Vec n → ℝ} {F : Vec n → Vec n} {x : Vec n}
    (hu : DifferentiableAt ℝ u x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun x' => u x' • F x') x = fderiv ℝ u x (F x) + u x * divergence F x := by
  have hv : F x = ∑ i, F x i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [divergence, divergence, fderiv_fun_smul hu hF]
  conv_rhs => rw [hv]
  simp [map_sum, Finset.mul_sum, Finset.sum_add_distrib, mul_comm, add_comm]

/-- For `h ∈ 𝒮_M`, the fiber `y ↦ h(x, y) M(y)` is integrable. -/
private theorem integrable_fiber_mul_maxwellian {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (x : Vec n) : Integrable fun y => h (x, y) * maxwellian y := by
  obtain ⟨G, hG, hhG⟩ := exists_dominating hh
  exact integrable_mul_maxwellian_of_le (C := 1) (hG 0)
    (hh.1.continuous.comp (continuous_const.prodMk continuous_id)) fun y => by
      simpa using (hhG x y).1

/-- For `h ∈ 𝒮_M`, the first velocity moment `y ↦ y h(x, y) M(y)` is integrable. -/
private theorem integrable_fiber_mul_maxwellian_smul {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (x : Vec n) : Integrable fun y => (h (x, y) * maxwellian y) • y := by
  obtain ⟨G, hG, hhG⟩ := exists_dominating hh
  refine (hG 1).mono' (((hh.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
    contDiff_maxwellian.continuous).smul continuous_id).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hM := (maxwellian_pos y).le
  have h0 := (hhG x y).1
  have hG0 : 0 ≤ G y := (abs_nonneg _).trans h0
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, pow_one]
  calc |h (x, y)| * maxwellian y * ‖y‖ ≤ G y * maxwellian y * (1 + ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h0 hM) (le_add_of_nonneg_left zero_le_one)
          (norm_nonneg _) (mul_nonneg hG0 hM)
    _ = (1 + ‖y‖) * G y * maxwellian y := by ring

/-- For `h ∈ 𝒮_M`, the first velocity moment `x ↦ ∫ y h(x, y) M(y) dy` is differentiable: its
coordinates `x ↦ ∫ yᵢ h(x, y) M(y) dy` are differentiable under the integral sign. -/
private theorem differentiableAt_integral_mul_maxwellian_smul {h : Vec n × Vec n → ℝ}
    (hh : MemSM h) (x : Vec n) :
    DifferentiableAt ℝ (fun x' => ∫ y, (h (x', y) * maxwellian y) • y) x := by
  rw [differentiableAt_euclidean]
  intro i
  have hcoord : (fun x' => (∫ y, (h (x', y) * maxwellian y) • y) i) =
      fun x' => ∫ y, y i * h (x', y) * maxwellian y := by
    funext x'
    rw [eval_integral_piLp (integrable_piLp_iff.1 (integrable_fiber_mul_maxwellian_smul hh x'))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hcoord]
  refine (hasFDerivAt_integral_mul_maxwellian (hh.1.of_le (by simp))
    (fun k _ => hh.exists_iteratedFDeriv_le k) (g := fun y => y i) (by fun_prop)
    ⟨1, 1, fun y => ?_⟩ x).differentiableAt
  have hyi : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  rw [one_mul, pow_one]
  exact hyi.trans (le_add_of_nonneg_left zero_le_one)

/-- For `h ∈ 𝒮_M`, the first velocity moment `x ↦ ∫ y r(x, y) M(y) dy` of `r = (I − Π)h` is
differentiable. -/
private theorem differentiableAt_integral_sub_mul_maxwellian_smul {h : Vec n × Vec n → ℝ}
    (hh : MemSM h) (x : Vec n) :
    DifferentiableAt ℝ
      (fun x' => ∫ y, ((h (x', y) - maxwellianProjection h x') * maxwellian y) • y) x := by
  have e : (fun x' => ∫ y, ((h (x', y) - maxwellianProjection h x') * maxwellian y) • y) =
      fun x' => ∫ y, (h (x', y) * maxwellian y) • y :=
    funext fun x' => integral_sub_maxwellianProjection_mul_maxwellian_smul h x'
  rw [e]
  exact differentiableAt_integral_mul_maxwellian_smul hh x

/-- The kinetic flux of `h` splits as `∫ (b + y) h M dy = b q + ∫ y r M dy` (l.2126–2127),
where `q = Πh` and `r = (I − Π)h`. -/
private theorem integral_mul_maxwellian_smul_add {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (b : Vec n → Vec n) (x : Vec n) :
    ∫ y, (h (x, y) * maxwellian y) • (b x + y) =
      maxwellianProjection h x • b x
        + ∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y := by
  simp only [smul_add]
  rw [integral_add ((integrable_fiber_mul_maxwellian hh x).smul_const _)
    (integrable_fiber_mul_maxwellian_smul hh x), integral_smul_const,
    integral_sub_maxwellianProjection_mul_maxwellian_smul]
  rfl

/-- **`0 = b·∇ₓq + ∇ₓ·∫ y r M dy`** (graph node `lem:basic-stationary-macro-micro#macro-equation`,
`main-ndim-projection.tex` l.2331–2338). If `h ∈ 𝒮_M` solves the first equation
`𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` (l.2101–2108) and `ΠR = 0`, then with
`q = Πh` and `r = (I − Π)h`,
`0 = Π𝒯h = ∇ₓ·(bq + ∫ y r M dy) = b·∇ₓq + ∇ₓ·∫ y r M dy`.
The divergence formula is `eq:T-projection` (graph node `lem:T-structure#polynomial-moment`,
l.1210–1215), whose integrations by parts are justified because `h ∈ 𝒮_M` (l.2135–2136), and the
last equality uses `∇ₓ·b = 0`. The identity holds for every real `ε` and every function `R`. -/
theorem inner_gradient_maxwellianProjection_add_divergence_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ}
    {h R : Vec n × Vec n → ℝ} (hh : MemSM h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (hR : ∀ x, maxwellianProjection R x = 0) (x : Vec n) :
    ⟪b x, ∇ (maxwellianProjection h) x⟫
        + divergence
          (fun x' => ∫ y, ((h (x', y) - maxwellianProjection h x') * maxwellian y) • y) x =
      0 := by
  have h0 := maxwellianProjection_transportOperator_eq_zero hb hh heq hR x
  rw [maxwellianProjection_transportOperator (hb.of_le (by simp)) hb_div (hh.1.of_le (by simp))
    (fun k _ => hh.exists_iteratedFDeriv_le k) x] at h0
  have hq : DifferentiableAt ℝ (maxwellianProjection h) x :=
    hh.contDiff_maxwellianProjection.differentiable (by simp) x
  have hbx : DifferentiableAt ℝ b x := hb.differentiable (by simp) x
  have hqb : DifferentiableAt ℝ (fun x' => maxwellianProjection h x' • b x') x := hq.smul hbx
  simp only [integral_mul_maxwellian_smul_add hh b] at h0
  rw [divergence_add hqb (differentiableAt_integral_sub_mul_maxwellian_smul hh x),
    divergence_smul_eq hq hbx, hb_div x, mul_zero, add_zero] at h0
  rw [real_inner_comm, inner_gradient_left]
  exact h0

/-! ## The projected equation -/

/-- The divergence is subtractive: `∇·(F − G) = ∇·F − ∇·G`. -/
private theorem divergence_sub {F G : Vec n → Vec n} {x : Vec n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y - G y) x = divergence F x - divergence G x := by
  simp only [divergence, fderiv_fun_sub hF hG, sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]

/-- The acceleration `c = (D_x b) b` of a smooth flow is smooth. -/
private theorem contDiff_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (acceleration b) :=
  (contDiff_infty_iff_fderiv.1 hb).2.clm_apply hb

/-- The gradient of a smooth function is smooth. -/
private theorem contDiff_gradient {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (∇ u) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp (contDiff_infty_iff_fderiv.1 hu).2

/-- The corrected flux `F u − ε ∇ₓu` of a smooth density is smooth. -/
private theorem contDiff_correctedFlux {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (correctedFlux b ε u) :=
  (hu.smul (hb.sub ((contDiff_acceleration hb).const_smul ε))).sub
    ((contDiff_gradient hu).const_smul ε)

/-- The flux defect is the kinetic flux minus the corrected flux of `q` (l.2126–2130):
`(F q − ε ∇ₓq) + 𝒟_ε = b q + ∫ y r M dy`. -/
private theorem correctedFlux_add_fluxDefect (b : Vec n → Vec n) (ε : ℝ)
    (h : Vec n × Vec n → ℝ) (x : Vec n) :
    correctedFlux b ε (maxwellianProjection h) x + fluxDefect b ε h x =
      maxwellianProjection h x • b x
        + ∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y := by
  simp only [correctedFlux, correctedDrift, fluxDefect, smul_sub, smul_add, smul_smul,
    mul_comm ε]
  abel

/-- **The projected equation `𝓛_ε q = −∇ₓ·𝒟_ε`** (graph node
`lem:basic-stationary-macro-micro#macro-equation`, `eq:basic-Leps-q-flux-defect`,
`main-ndim-projection.tex` l.2339–2343). If `h ∈ 𝒮_M` solves the first equation
`𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` (l.2101–2108) and `ΠR = 0`, then
`q = Πh` satisfies `𝓛_ε q = −∇ₓ·𝒟_ε`, where `𝓛_ε w = ∇ₓ·(Fw) − εΔₓw` is the operator of
`eq:Leps-def` (l.686–692), `F = b − εc` (l.155–165), and `𝒟_ε` is the flux defect of
`eq:flux-defect` (l.2117–2125). This is `0 = b·∇ₓq + ∇ₓ·∫ y r M dy` rewritten by the
definitions of `𝓛_ε` and `𝒟_ε`. The identity holds for every real `ε` and every function `R`. -/
theorem stationaryCorrectedOperator_maxwellianProjection {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ}
    {h R : Vec n × Vec n → ℝ} (hh : MemSM h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (hR : ∀ x, maxwellianProjection R x = 0) (x : Vec n) :
    stationaryCorrectedOperator b ε (maxwellianProjection h) x =
      -divergence (fluxDefect b ε h) x := by
  have hqs := hh.contDiff_maxwellianProjection
  have hq : DifferentiableAt ℝ (maxwellianProjection h) x := hqs.differentiable (by simp) x
  have hbx : DifferentiableAt ℝ b x := hb.differentiable (by simp) x
  have hqb : DifferentiableAt ℝ (fun x' => maxwellianProjection h x' • b x') x := hq.smul hbx
  have hΦ := differentiableAt_integral_sub_mul_maxwellian_smul hh x
  have hS : DifferentiableAt ℝ (fun x' => maxwellianProjection h x' • b x'
      + ∫ y, ((h (x', y) - maxwellianProjection h x') * maxwellian y) • y) x := hqb.add hΦ
  have hJ : DifferentiableAt ℝ (correctedFlux b ε (maxwellianProjection h)) x :=
    (contDiff_correctedFlux hb ε hqs).differentiable (by simp) x
  have hD : fluxDefect b ε h = fun x' => (maxwellianProjection h x' • b x'
      + ∫ y, ((h (x', y) - maxwellianProjection h x') * maxwellian y) • y)
        - correctedFlux b ε (maxwellianProjection h) x' :=
    funext fun x' => eq_sub_of_add_eq' (correctedFlux_add_fluxDefect b ε h x')
  have h3 := inner_gradient_maxwellianProjection_add_divergence_eq_zero hb hb_div hh heq hR x
  rw [real_inner_comm, inner_gradient_left] at h3
  rw [← divergence_correctedFlux hb ε hqs x, hD, divergence_sub hS hJ, divergence_add hqb hΦ,
    divergence_smul_eq hq hbx, hb_div x, mul_zero, add_zero, h3, zero_sub, neg_neg]

end StationaryKFP
