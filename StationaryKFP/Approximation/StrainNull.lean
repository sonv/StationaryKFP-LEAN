/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The null case of the strain-rate tensor

The last sentence of `lem:corrector-coercivity` in `main-ndim-projection.tex` (commit `1f1676f`,
l.1449): for a smooth `ℤⁿ`-periodic `b`, the strain-rate tensor `S = ½ (D_x b + (D_x b)^⊤)`
vanishes identically if and only if `b` is constant (graph node
`lem:corrector-coercivity#killing-null-case`, proof l.1492–1513).

The source differentiates the Killing relation `∂ᵢbⱼ + ∂ⱼbᵢ = 0` and uses the symmetry of second
derivatives to show that `D_x b` is a constant antisymmetric matrix `A`, so `b(x) = Ax + b₀`, and
periodicity forces `A = 0`. We integrate the Killing relation instead, which needs only one
derivative: `S ≡ 0` makes `⟪D_x b(x) v, v⟫ = 0` for all `x, v`, so `t ↦ ⟪b(tv), v⟫` is constant
and `⟪b(v) − b(0), v⟫ = 0`. Applied to `v = w` and `v = w + eᵢ`, where `b(w + eᵢ) = b(w)` by
periodicity, this gives `b(w)ᵢ = b(0)ᵢ`.
-/

public section

open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- If the strain-rate tensor of `b` vanishes at `x`, then `D_x b(x)` is antisymmetric:
`⟪D_x b(x) v, v⟫ = 0` for every `v`. -/
private theorem inner_fderiv_apply_self_eq_zero {b : Vec n → Vec n} {x : Vec n}
    (h : ∀ i j, strainRate b x i j = 0) (v : Vec n) : ⟪fderiv ℝ b x v, v⟫ = 0 := by
  set D := fderiv ℝ b x
  have hJ : ∀ i j, D (EuclideanSpace.single j 1) i = -D (EuclideanSpace.single i 1) j := by
    intro i j
    have := h i j
    simp only [strainRate, jacobianEntry] at this
    linarith
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hDv : ∀ i, D v i = ∑ j, v j * D (EuclideanSpace.single j 1) i := by
    intro i
    conv_lhs => rw [hv]
    simp
  have h1 : ⟪D v, v⟫ = ∑ i, ∑ j, v i * v j * D (EuclideanSpace.single j 1) i := by
    simp [PiLp.inner_apply, hDv, Finset.mul_sum, mul_assoc]
  have h2 : ∑ i, ∑ j, v i * v j * D (EuclideanSpace.single j 1) i =
      -∑ i, ∑ j, v i * v j * D (EuclideanSpace.single j 1) i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hJ i j]
    ring
  linarith

/-- If `D_x b(x)` is antisymmetric at every `x`, then `t ↦ ⟪b(tv), v⟫` is constant, so
`⟪b(v), v⟫ = ⟪b(0), v⟫`. -/
private theorem inner_apply_self_eq_inner_apply_zero {b : Vec n → Vec n}
    (hb : Differentiable ℝ b) (h : ∀ x v, ⟪fderiv ℝ b x v, v⟫ = 0) (v : Vec n) :
    ⟪b v, v⟫ = ⟪b 0, v⟫ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ⟪b (t • v), v⟫) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have h2 : HasDerivAt (fun t : ℝ => b (t • v)) (fderiv ℝ b (t • v) v) t :=
      (hb (t • v)).hasFDerivAt.comp_hasDerivAt t h1
    convert h2.inner ℝ (hasDerivAt_const t v) using 1
    simp [h (t • v) v]
  have := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) 1 0
  simpa using this

/-- The lattice vector of the `i`-th unit integer vector is the `i`-th standard basis vector. -/
private theorem latticeVec_single (i : Fin n) :
    latticeVec (Pi.single i 1) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [latticeVec]
  · simp [latticeVec, hji]

/-- **The null case of the strain-rate tensor** (graph node
`lem:corrector-coercivity#killing-null-case`, `main-ndim-projection.tex` l.1449, proof
l.1492–1513). For a smooth `ℤⁿ`-periodic `b`, the strain-rate tensor `S` vanishes identically if
and only if `b` is constant. -/
theorem strainRate_eq_zero_iff {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : (∀ x i j, strainRate b x i j = 0) ↔ ∃ b₀, ∀ x, b x = b₀ := by
  constructor
  · intro h
    have K := inner_apply_self_eq_inner_apply_zero (hb.differentiable (by simp))
      (fun x v => inner_fderiv_apply_self_eq_zero (h x) v)
    refine ⟨b 0, fun w => ?_⟩
    ext i
    have h1 := K w
    have h2 := K (w + latticeVec (Pi.single i 1))
    rw [hb_per, latticeVec_single, inner_add_right, inner_add_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at h2
    simp only [one_mul, RCLike.conj_to_real] at h2
    linarith
  · rintro ⟨b₀, hb₀⟩ x i j
    obtain rfl : b = fun _ => b₀ := funext hb₀
    simp [strainRate, jacobianEntry]

end StationaryKFP
