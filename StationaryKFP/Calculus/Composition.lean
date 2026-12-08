/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Chain rules and interior extrema on `ℝⁿ`

The chain rules `∇(Φ ∘ u) = Φ'(u) ∇u` and `Δ(Φ ∘ u) = Φ'(u) Δu + Φ''(u) |∇u|²` for the gradient
`∇_x` and the Laplacian `Δ_x` of `eq:approx` (`main-ndim-projection.tex`, commit `1f1676f`,
l.155–165) and of its stationary form `eq:stationary-approx` (l.228–231), and the first- and
second-order conditions at an interior extremum: `∇u = 0` and `Δu ≥ 0` at a local minimum, `Δu ≤ 0`
at a local maximum.


They are infrastructure for the Kato–Hopf route, the proof (`IsCorrectedStationaryDensity.pos`) that
every normalized smooth solution of `eq:stationary-approx` is positive, in place of the Krein–Rutman
theorem and the strong maximum principle cited at l.232–237: Kato's bound applies the corrected
operator to `Φ_δ ∘ u` with `Φ_δ(s) = √(s² + δ²)`, and the Hopf lemma uses the second-order condition
at an interior minimum. No graph node of its own.
-/

public section

open scoped Gradient Laplacian Topology

namespace StationaryKFP

variable {n : ℕ}

/-! ### Chain rules -/

/-- The chain rule for the gradient: `∇(Φ ∘ u) = Φ'(u) ∇u`. Here `∇` is the gradient
`∇_x` of `eq:approx` and `eq:stationary-approx` (`main-ndim-projection.tex`, l.155–165 and
l.228–231). -/
theorem gradient_comp {Φ : ℝ → ℝ} {u : Vec n → ℝ} {x : Vec n}
    (hΦ : DifferentiableAt ℝ Φ (u x)) (hu : DifferentiableAt ℝ u x) :
    ∇ (fun y => Φ (u y)) x = deriv Φ (u x) • ∇ u x := by
  have h : fderiv ℝ (fun y => Φ (u y)) x = deriv Φ (u x) • fderiv ℝ u x :=
    (hΦ.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt).fderiv
  simp [gradient, h]

/-- The squared norm of the gradient is the sum of the squared partial derivatives. -/
private theorem norm_gradient_sq_eq_sum (u : Vec n → ℝ) (x : Vec n) :
    ‖∇ u x‖ ^ 2 = ∑ j, fderiv ℝ u x (EuclideanSpace.single j 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [gradient_apply, sq]

/-- The chain rule for the Laplacian: `Δ(Φ ∘ u) = Φ'(u) Δu + Φ''(u) |∇u|²`. Here `Δ`
and `∇` are the Laplacian `Δ_x` and the gradient `∇_x` of `eq:approx` and
`eq:stationary-approx` (`main-ndim-projection.tex`, l.155–165 and l.228–231). -/
theorem laplacian_comp {Φ : ℝ → ℝ} {u : Vec n → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hu : ContDiff ℝ 2 u)
    (x : Vec n) :
    Δ (fun y => Φ (u y)) x =
      deriv Φ (u x) * Δ u x + deriv (deriv Φ) (u x) * ‖∇ u x‖ ^ 2 := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hΦ'd : Differentiable ℝ (deriv Φ) := hΦ.differentiable_deriv_two
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hDud : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have h1 : fderiv ℝ (fun y => Φ (u y)) = fun y => deriv Φ (u y) • fderiv ℝ u y := by
    funext y
    exact ((hΦd (u y)).hasDerivAt.comp_hasFDerivAt y (hud y).hasFDerivAt).fderiv
  have hc : HasFDerivAt (fun y => deriv Φ (u y)) (deriv (deriv Φ) (u x) • fderiv ℝ u x) x :=
    (hΦ'd (u x)).hasDerivAt.comp_hasFDerivAt x (hud x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => deriv Φ (u y) • fderiv ℝ u y)
      (deriv Φ (u x) • fderiv ℝ (fderiv ℝ u) x +
        (deriv (deriv Φ) (u x) • fderiv ℝ u x).smulRight (fderiv ℝ u x)) x :=
    hc.fun_smul (hDud x).hasFDerivAt
  rw [laplacian_eq_sum, laplacian_eq_sum, h1, h2.fderiv, norm_gradient_sq_eq_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-! ### Interior extrema -/

/-- The second-order necessary condition at a local minimum of a `C²` function of one variable:
`g'' ≥ 0`, for the Hopf lemma of the Kato–Hopf route, which replaces the strong maximum principle of
`main-ndim-projection.tex`, l.232–237. -/
theorem deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {t : ℝ} (hg : ContDiff ℝ 2 g)
    (h : IsLocalMin g t) : 0 ≤ deriv (deriv g) t := by
  refine not_lt.mp fun hneg => ?_
  have hmax : IsLocalMax g t :=
    isLocalMax_of_deriv_deriv_neg hneg h.deriv_eq_zero hg.continuous.continuousAt
  have hconst : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [h, hmax] with y h₁ h₂ using le_antisymm h₂ h₁
  have hzero : deriv (deriv g) t = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact hneg.ne hzero

/-- The first-order condition at a local minimum: `∇u = 0`. Here `∇` is the gradient
`∇_x` of `eq:approx` and `eq:stationary-approx` (`main-ndim-projection.tex`, l.155–165 and
l.228–231). No differentiability is assumed: where `u` is not differentiable, `∇ u x` is Mathlib's
junk value `0`. -/
theorem gradient_eq_zero_of_isLocalMin {u : Vec n → ℝ} {x : Vec n} (h : IsLocalMin u x) :
    ∇ u x = 0 := by
  simp [gradient, h.fderiv_eq_zero]

/-- The second derivative of `u` along the line `t ↦ x + t • v`, at `t = 0`. -/
private theorem deriv_deriv_comp_line {u : Vec n → ℝ} (hu : ContDiff ℝ 2 u) (x v : Vec n) :
    deriv (deriv fun t : ℝ => u (x + t • v)) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hDud : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd : deriv (fun t : ℝ => u (x + t • v)) = fun t => fderiv ℝ u (x + t • v) v := by
    funext t
    exact ((hud (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have h2 :=
    (hasFDerivAt_fderiv_apply (hDud (x + (0 : ℝ) • v)) v).comp_hasDerivAt (0 : ℝ) (hγ 0)
  rw [hd]
  exact h2.deriv.trans (by simp)

/-- The second-order necessary condition at a local minimum: `Δu ≥ 0`, for the Hopf lemma of the
Kato–Hopf route. Here `Δ` is the Laplacian `Δ_x` of `eq:approx` and `eq:stationary-approx`
(`main-ndim-projection.tex`, l.155–165 and l.228–231). -/
theorem laplacian_nonneg_of_isLocalMin {u : Vec n → ℝ} {x : Vec n} (hu : ContDiff ℝ 2 u)
    (h : IsLocalMin u x) : 0 ≤ Δ u x := by
  rw [laplacian_eq_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [← deriv_deriv_comp_line hu x (EuclideanSpace.single j 1)]
  have hγ : Continuous fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ) := by
    fun_prop
  have hmin : IsLocalMin u (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using h
  exact deriv_deriv_nonneg_of_isLocalMin (hu.comp (by fun_prop))
    (IsLocalMin.comp_continuous (g := fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
      (b := 0) hmin hγ.continuousAt)

/-- The second-order necessary condition at a local maximum: `Δu ≤ 0`. Here `Δ` is the
Laplacian `Δ_x` of `eq:approx` and `eq:stationary-approx` (`main-ndim-projection.tex`,
l.155–165 and l.228–231). -/
theorem laplacian_nonpos_of_isLocalMax {u : Vec n → ℝ} {x : Vec n} (hu : ContDiff ℝ 2 u)
    (h : IsLocalMax u x) : Δ u x ≤ 0 := by
  have hmin := laplacian_nonneg_of_isLocalMin hu.neg h.neg
  have hneg : Δ (fun y => -u y) x = -Δ u x :=
    congrFun (InnerProductSpace.laplacian_neg (f := u)) x
  linarith

end StationaryKFP
