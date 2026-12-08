/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import StationaryKFP.Gaussian.Basic

/-!
# Gaussian integration by parts and `ΠLf = 0`

Gaussian integration by parts in the centered velocity `y`, against the standard Gaussian
`M(y) = (2π)^{-n/2} e^{-|y|²/2}` (`maxwellian`), and its consequences for the Ornstein–Uhlenbeck
operator `L = Δ_y − y·∇_y` (`ornsteinUhlenbeck`) of `main-ndim-projection.tex` (commit `1f1676f`):

- graph node `ext:gaussian-ibp` (statement source l.741–769, used at l.1165, l.2266–2275,
  l.2386–2391 and l.2853): `∫ ∂_{y_i}F M dy = ∫ y_i F M dy`; `∫ (Lg) M dy = 0`, the integrated
  form of `L*M = 0`; `∫ (Lf) g M dy = −∫ ∇_y f·∇_y g M dy`; the symmetry
  `∫ (Lf) g M dy = ∫ f (Lg) M dy` of `L` on `L²(M dy)`; and `−∫ f (Lf) M dy = ∫ |∇_y f|² M dy`;
- graph node `sec:approximation#Pi-L-zero` (l.1165–1166, with `L` and `Π` from l.1082–1086):
  `ΠLf = 0` whenever the integrations by parts are justified.

The proviso "whenever the integrations by parts are justified" (l.1165–1166) is made explicit.
Besides the differentiability of the functions, each statement assumes only that the products of
`M` with the functions, their first and second partial derivatives along the coordinate axes and
the coordinate weights `y_i` that occur in the integrations by parts are integrable on `ℝⁿ`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Coordinate formulas -/

/-- The partial derivative `∂ᵢ M = −yᵢ M`. -/
private theorem fderiv_maxwellian_single (y : Vec n) (i : Fin n) :
    fderiv ℝ maxwellian y (EuclideanSpace.single i 1) = -(maxwellian y * y i) := by
  rw [(hasFDerivAt_maxwellian y).fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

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

private theorem differentiable_fderiv {g : Vec n → ℝ} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ (fderiv ℝ g) :=
  (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero

private theorem differentiable_fderiv_apply {g : Vec n → ℝ} (hg : ContDiff ℝ 2 g) (u : Vec n) :
    Differentiable ℝ fun y => fderiv ℝ g y u :=
  (differentiable_fderiv hg).clm_apply (differentiable_const u)

/-- `∂ᵥ(∂ᵤg) = D²g(v, u)`. -/
private theorem fderiv_fderiv_apply {g : Vec n → ℝ} (hg : ContDiff ℝ 2 g) (y u v : Vec n) :
    fderiv ℝ (fun y => fderiv ℝ g y u) y v = fderiv ℝ (fderiv ℝ g) y v u := by
  rw [fderiv_clm_apply (differentiable_fderiv hg y) (differentiableAt_const u)]
  simp

/-- The product rule `∂ᵤ(∂ᵤf · g) = ∂ᵤ∂ᵤf · g + ∂ᵤf · ∂ᵤg`. -/
private theorem fderiv_fderiv_mul {f g : Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : Differentiable ℝ g) (y u : Vec n) :
    fderiv ℝ (fun y => fderiv ℝ f y u * g y) y u =
      fderiv ℝ (fderiv ℝ f) y u u * g y + fderiv ℝ f y u * fderiv ℝ g y u := by
  rw [fderiv_fun_mul (differentiable_fderiv_apply hf u y) (hg y)]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_fderiv_apply hf]
  ring

/-- The product rule `∂ᵤ(f · ∂ᵤg) = ∂ᵤf · ∂ᵤg + f · ∂ᵤ∂ᵤg`. -/
private theorem fderiv_mul_fderiv {f g : Vec n → ℝ} (hf : Differentiable ℝ f)
    (hg : ContDiff ℝ 2 g) (y u : Vec n) :
    fderiv ℝ (fun y => f y * fderiv ℝ g y u) y u =
      fderiv ℝ f y u * fderiv ℝ g y u + f y * fderiv ℝ (fderiv ℝ g) y u u := by
  rw [fderiv_fun_mul (hf y) (differentiable_fderiv_apply hg u y)]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_fderiv_apply hg]
  ring

/-! ## Gaussian integration by parts -/

/-- **Gaussian integration by parts** (graph node `ext:gaussian-ibp`, l.741–769, in the form used
at l.2266–2275): `∫ ∂_{y_i}F M dy = ∫ y_i F M dy`, since `∂_{y_i}M = −y_i M`, when the three
integrals converge. -/
theorem integral_partialDeriv_mul_maxwellian {F : Vec n → ℝ} (hF : Differentiable ℝ F)
    (i : Fin n)
    (h₁ : Integrable fun y => fderiv ℝ F y (EuclideanSpace.single i 1) * maxwellian y)
    (h₂ : Integrable fun y => y i * F y * maxwellian y)
    (h₃ : Integrable fun y => F y * maxwellian y) :
    ∫ y, fderiv ℝ F y (EuclideanSpace.single i 1) * maxwellian y =
      ∫ y, y i * F y * maxwellian y := by
  have hM : ∀ y, F y * fderiv ℝ maxwellian y (EuclideanSpace.single i 1) =
      -(y i * F y * maxwellian y) := fun y => by
    rw [fderiv_maxwellian_single]
    ring
  have h₂' : Integrable fun y => F y * fderiv ℝ maxwellian y (EuclideanSpace.single i 1) := by
    simp_rw [hM]
    exact h₂.fun_neg
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂' h₃
    (fun y _ => hF y) (fun y _ => (hasFDerivAt_maxwellian y).differentiableAt)
  simp only [hM, integral_neg, neg_inj] at h
  exact h.symm

/-- `L*M = 0` in integrated form (graph node `ext:gaussian-ibp`, l.741–749): for a `C²` function
`g` of `y`, `∫ (Lg) M dy = ∫ (Δg − y·∇g) M dy = 0` when the integrations by parts are justified,
that is, when `∂ᵢ∂ᵢg M`, `yᵢ ∂ᵢg M` and `∂ᵢg M` are integrable for every `i`. -/
theorem integral_ornsteinUhlenbeck_fiber_mul_maxwellian {g : Vec n → ℝ} (hg : ContDiff ℝ 2 g)
    (hg₂ : ∀ i, Integrable fun y => fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) * maxwellian y)
    (hyg : ∀ i, Integrable fun y =>
      y i * fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y)
    (hg₁ : ∀ i, Integrable fun y => fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y) :
    ∫ y, (Δ g y - ⟪y, ∇ g y⟫) * maxwellian y = 0 := by
  simp_rw [ornsteinUhlenbeck_fiber_mul_eq_sum]
  rw [integral_finsetSum _ fun i _ => (hg₂ i).sub' (hyg i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_sub (hg₂ i) (hyg i), sub_eq_zero]
  have h₁ : Integrable fun y => fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single i 1) * maxwellian y := by
    simpa only [fderiv_fderiv_apply hg] using hg₂ i
  have h := integral_partialDeriv_mul_maxwellian
    (differentiable_fderiv_apply hg (EuclideanSpace.single i 1)) i h₁ (hyg i) (hg₁ i)
  simpa only [fderiv_fderiv_apply hg] using h

/-- **`ΠLf = 0`** (graph node `sec:approximation#Pi-L-zero`, l.1165–1166; `L` and `Π` as at
l.1082–1086): at a point `x` where `y ↦ f(x, y)` is `C²` and the integrations by parts in `y`
against `M` are justified, that is, where `∂ᵢ∂ᵢf(x, ·) M`, `yᵢ ∂ᵢf(x, ·) M` and `∂ᵢf(x, ·) M`
are integrable for every `i`, the Maxwellian projection of `Lf` vanishes. -/
theorem maxwellianProjection_ornsteinUhlenbeck {f : Vec n × Vec n → ℝ} {x : Vec n}
    (hf : ContDiff ℝ 2 fun y => f (x, y))
    (hf₂ : ∀ i, Integrable fun y => fderiv ℝ (fderiv ℝ fun y' => f (x, y')) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * maxwellian y)
    (hyf : ∀ i, Integrable fun y =>
      y i * fderiv ℝ (fun y' => f (x, y')) y (EuclideanSpace.single i 1) * maxwellian y)
    (hf₁ : ∀ i, Integrable fun y =>
      fderiv ℝ (fun y' => f (x, y')) y (EuclideanSpace.single i 1) * maxwellian y) :
    maxwellianProjection (ornsteinUhlenbeck f) x = 0 :=
  integral_ornsteinUhlenbeck_fiber_mul_maxwellian (g := fun y => f (x, y)) hf hf₂ hyf hf₁

/-- **Gaussian integration by parts for `L`** (graph node `ext:gaussian-ibp`, l.741–769): for
`C²` `f` and `C¹` `g`, `∫ (Lf) g M dy = −∫ ∇_y f·∇_y g M dy` when the integrations by parts are
justified, that is, when `∂ᵢ∂ᵢf g M`, `yᵢ ∂ᵢf g M`, `∂ᵢf g M` and `∂ᵢf ∂ᵢg M` are integrable for
every `i`. -/
theorem integral_ornsteinUhlenbeck_fiber_mul_mul_maxwellian {f g : Vec n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf₂ : ∀ i, Integrable fun y => fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) * g y * maxwellian y)
    (hyf : ∀ i, Integrable fun y =>
      y i * fderiv ℝ f y (EuclideanSpace.single i 1) * g y * maxwellian y)
    (hf₁ : ∀ i, Integrable fun y =>
      fderiv ℝ f y (EuclideanSpace.single i 1) * g y * maxwellian y)
    (hfg : ∀ i, Integrable fun y => fderiv ℝ f y (EuclideanSpace.single i 1) *
      fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y) :
    ∫ y, (Δ f y - ⟪y, ∇ f y⟫) * g y * maxwellian y = -∫ y, ⟪∇ f y, ∇ g y⟫ * maxwellian y := by
  have hg' : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hL : ∀ y, (Δ f y - ⟪y, ∇ f y⟫) * g y * maxwellian y =
      ∑ i, (fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) *
          g y * maxwellian y -
        y i * fderiv ℝ f y (EuclideanSpace.single i 1) * g y * maxwellian y) := fun y => by
    rw [mul_assoc, ornsteinUhlenbeck_fiber_mul_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∀ y, ⟪∇ f y, ∇ g y⟫ * maxwellian y = ∑ i, fderiv ℝ f y (EuclideanSpace.single i 1) *
      fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y := fun y => by
    simp only [inner_eq_sum_mul, Finset.sum_mul, gradient_apply_eq_fderiv]
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun i _ => (hf₂ i).sub' (hyf i),
    integral_finsetSum _ fun i _ => hfg i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : Integrable fun y => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1) * g y)
      y (EuclideanSpace.single i 1) * maxwellian y := by
    simp only [fderiv_fderiv_mul hf hg', add_mul]
    exact (hf₂ i).add (hfg i)
  have h₂ : Integrable fun y =>
      y i * (fderiv ℝ f y (EuclideanSpace.single i 1) * g y) * maxwellian y := by
    simpa only [mul_assoc] using hyf i
  have h := integral_partialDeriv_mul_maxwellian
    ((differentiable_fderiv_apply hf (EuclideanSpace.single i 1)).fun_mul hg') i h₁ h₂ (hf₁ i)
  simp only [fderiv_fderiv_mul hf hg', add_mul, ← mul_assoc] at h
  rw [integral_add (hf₂ i) (hfg i)] at h
  rw [integral_sub (hf₂ i) (hyf i)]
  linarith

/-- **Symmetry of `L` on `L²(M dy)`** (graph node `ext:gaussian-ibp`, l.741–769, used at l.2853):
for `C²` `f` and `g`, `∫ (Lf) g M dy = ∫ f (Lg) M dy` when the integrations by parts are justified,
that is, when `∂ᵢ∂ᵢf g M`, `f ∂ᵢ∂ᵢg M`, `yᵢ ∂ᵢf g M`, `yᵢ f ∂ᵢg M`, `∂ᵢf g M` and `f ∂ᵢg M` are
integrable for every `i`. -/
theorem integral_mul_ornsteinUhlenbeck_fiber_symm {f g : Vec n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf₂ : ∀ i, Integrable fun y => fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) * g y * maxwellian y)
    (hg₂ : ∀ i, Integrable fun y => f y * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) * maxwellian y)
    (hyf : ∀ i, Integrable fun y =>
      y i * fderiv ℝ f y (EuclideanSpace.single i 1) * g y * maxwellian y)
    (hyg : ∀ i, Integrable fun y =>
      y i * f y * fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y)
    (hf₁ : ∀ i, Integrable fun y =>
      fderiv ℝ f y (EuclideanSpace.single i 1) * g y * maxwellian y)
    (hg₁ : ∀ i, Integrable fun y =>
      f y * fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y) :
    ∫ y, (Δ f y - ⟪y, ∇ f y⟫) * g y * maxwellian y =
      ∫ y, f y * (Δ g y - ⟪y, ∇ g y⟫) * maxwellian y := by
  have hf' : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hg' : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hL : ∀ y, (Δ f y - ⟪y, ∇ f y⟫) * g y * maxwellian y =
      ∑ i, (fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) *
          g y * maxwellian y -
        y i * fderiv ℝ f y (EuclideanSpace.single i 1) * g y * maxwellian y) := fun y => by
    rw [mul_assoc, ornsteinUhlenbeck_fiber_mul_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∀ y, f y * (Δ g y - ⟪y, ∇ g y⟫) * maxwellian y =
      ∑ i, (f y * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) * maxwellian y -
        y i * f y * fderiv ℝ g y (EuclideanSpace.single i 1) * maxwellian y) := fun y => by
    rw [mul_comm (f y), mul_assoc, ornsteinUhlenbeck_fiber_mul_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun i _ => (hf₂ i).sub' (hyf i),
    integral_finsetSum _ fun i _ => (hg₂ i).sub' (hyg i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Integrate by parts `F = ∂ᵢf · g − f · ∂ᵢg`, whose derivative `∂ᵢ∂ᵢf · g − f · ∂ᵢ∂ᵢg`
  -- contains no product of first derivatives.
  have hF : ∀ y, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1) * g y -
      f y * fderiv ℝ g y (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g y -
        f y * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
    fun y => by
      rw [fderiv_fun_sub ((differentiable_fderiv_apply hf _).fun_mul hg' y)
        (hf'.fun_mul (differentiable_fderiv_apply hg _) y), sub_apply,
        fderiv_fderiv_mul hf hg', fderiv_mul_fderiv hf' hg]
      ring
  have h₁ : Integrable fun y => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1) *
      g y - f y * fderiv ℝ g y (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) *
        maxwellian y := by
    simp only [hF, sub_mul]
    exact (hf₂ i).sub (hg₂ i)
  have h₂ : Integrable fun y => y i * (fderiv ℝ f y (EuclideanSpace.single i 1) * g y -
      f y * fderiv ℝ g y (EuclideanSpace.single i 1)) * maxwellian y := by
    simp only [mul_sub, sub_mul, ← mul_assoc]
    exact (hyf i).sub (hyg i)
  have h₃ : Integrable fun y => (fderiv ℝ f y (EuclideanSpace.single i 1) * g y -
      f y * fderiv ℝ g y (EuclideanSpace.single i 1)) * maxwellian y := by
    simp only [sub_mul]
    exact (hf₁ i).sub (hg₁ i)
  have h := integral_partialDeriv_mul_maxwellian
    (((differentiable_fderiv_apply hf _).fun_mul hg').fun_sub
      (hf'.fun_mul (differentiable_fderiv_apply hg _))) i h₁ h₂ h₃
  simp only [hF, mul_sub, sub_mul, ← mul_assoc] at h
  rw [integral_sub (hf₂ i) (hg₂ i), integral_sub (hyf i) (hyg i)] at h
  rw [integral_sub (hf₂ i) (hyf i), integral_sub (hg₂ i) (hyg i)]
  linarith

/-- **Energy identity for `L`** (graph node `ext:gaussian-ibp`, l.766–769, used at l.2386–2391):
for `C²` `f`, `−∫ f (Lf) M dy = ∫ |∇_y f|² M dy` when the integrations by parts are justified,
that is, when `f ∂ᵢ∂ᵢf M`, `yᵢ f ∂ᵢf M`, `f ∂ᵢf M` and `∂ᵢf ∂ᵢf M` are integrable for every
`i`. -/
theorem neg_integral_mul_ornsteinUhlenbeck_fiber {f : Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₂ : ∀ i, Integrable fun y => f y * fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) * maxwellian y)
    (hyf : ∀ i, Integrable fun y =>
      y i * f y * fderiv ℝ f y (EuclideanSpace.single i 1) * maxwellian y)
    (hf₁ : ∀ i, Integrable fun y =>
      f y * fderiv ℝ f y (EuclideanSpace.single i 1) * maxwellian y)
    (hff : ∀ i, Integrable fun y => fderiv ℝ f y (EuclideanSpace.single i 1) *
      fderiv ℝ f y (EuclideanSpace.single i 1) * maxwellian y) :
    -∫ y, f y * (Δ f y - ⟪y, ∇ f y⟫) * maxwellian y = ∫ y, ‖∇ f y‖ ^ 2 * maxwellian y := by
  have h := integral_ornsteinUhlenbeck_fiber_mul_mul_maxwellian (g := f) hf (hf.of_le one_le_two)
    (fun i => by simpa only [mul_comm (f _)] using hf₂ i)
    (fun i => by simpa only [mul_assoc, mul_comm (f _)] using hyf i)
    (fun i => by simpa only [mul_comm (f _)] using hf₁ i) hff
  simp only [real_inner_self_eq_norm_sq] at h
  have hc : ∫ y, f y * (Δ f y - ⟪y, ∇ f y⟫) * maxwellian y =
      ∫ y, (Δ f y - ⟪y, ∇ f y⟫) * f y * maxwellian y := by
    simp only [mul_comm (f _)]
  rw [hc, h, neg_neg]

end StationaryKFP
