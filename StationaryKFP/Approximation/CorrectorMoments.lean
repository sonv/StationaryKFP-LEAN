/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Gaussian.Basic
import all StationaryKFP.Gaussian.Moments  -- for its private integrability and moment lemmas
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Velocity moments of the kinetic corrector

The Gaussian velocity moments of the kinetic corrector
`g[a] = −y·(∇_x a + c a) − ½ a (y⊗y − Id) : S` (`kineticCorrector`), graph node
`eq:g-corrector-moments` of `main-ndim-projection.tex` (commit `1f1676f`, statement l.1351–1359,
proof l.1360–1366): at every `x`, `Π g[a] = 0`, `∫ y M g[a] dy = −(∇_x a + c a)` and
`∫ y ⊗ y M g[a] dy = −a S`, the last one entrywise.

For fixed `x`, `g[a](x, ·)` is a polynomial of degree two in `y`, so these are linear
combinations of the Gaussian moments of `StationaryKFP.Gaussian.Moments` (graph node
`ext:gaussian-moments`, l.1360–1366): both terms of `g[a]` have zero average, the term of degree two
carries no flux since the odd moments vanish, and the fourth-moment identity
`∫ yᵢ yⱼ (yₖ yₗ − δₖₗ) M dy = δᵢₖ δⱼₗ + δᵢₗ δⱼₖ` (l.1366) gives `−½ a (Sᵢⱼ + Sⱼᵢ) = −a Sᵢⱼ`.
That module is imported with `import all`, so that its private lemmas (integrability of
polynomial-growth functions against `M`, and the moments `∫ (yₖ yₗ − δₖₗ) M dy = 0` and
`∫ yₘ (yₖ yₗ − δₖₗ) M dy = 0`) are used here rather than duplicated.

The identities hold at each `x` for arbitrary functions `a` and `Da`, so the smoothness of the
density `a` that the source assumes (l.1312) is not needed.
-/

public section

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Moments of the corrector against a weight -/

/-- The integrand `P g[a] M`, expanded in the moments of `M`. -/
private theorem mul_kineticCorrector_mul_maxwellian_eq (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) (P : Vec n → ℝ) (y : Vec n) :
    P y * kineticCorrector b a Da (x, y) * maxwellian y =
      -∑ l, (Da x + a x • acceleration b x) l * (P y * y l * maxwellian y)
        - (1 / 2) * a x * ∑ i, ∑ j,
          strainRate b x i j * (P y * hermiteQuadratic y i j * maxwellian y) := by
  have e₁ : ∑ l, (Da x + a x • acceleration b x) l * (P y * y l * maxwellian y) =
      ⟪y, Da x + a x • acceleration b x⟫ * (P y * maxwellian y) := by
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have e₂ : ∑ i, ∑ j, strainRate b x i j * (P y * hermiteQuadratic y i j * maxwellian y) =
      (∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j) * (P y * maxwellian y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e₁, e₂, kineticCorrector]
  ring

private theorem integrable_sum_coord_mul_maxwellian (w : Vec n) {P : Vec n → ℝ}
    (hP : PolyGrowth P) : Integrable fun y => ∑ l, w l * (P y * y l * maxwellian y) :=
  integrable_finsetSum _ fun l _ => (hP.mul (.coord l)).integrable.const_mul _

private theorem integrable_sum_hermiteQuadratic_mul_maxwellian (A : Fin n → Fin n → ℝ)
    {P : Vec n → ℝ} (hP : PolyGrowth P) (i : Fin n) :
    Integrable fun y => ∑ j, A i j * (P y * hermiteQuadratic y i j * maxwellian y) :=
  integrable_finsetSum _ fun j _ => (hP.mul (.hermite i j)).integrable.const_mul _

private theorem integrable_mul_kineticCorrector_mul_maxwellian (b : Vec n → Vec n)
    (a : Vec n → ℝ) (Da : Vec n → Vec n) (x : Vec n) {P : Vec n → ℝ} (hP : PolyGrowth P) :
    Integrable fun y => P y * kineticCorrector b a Da (x, y) * maxwellian y := by
  simp_rw [mul_kineticCorrector_mul_maxwellian_eq b a Da x P]
  exact (integrable_sum_coord_mul_maxwellian _ hP).fun_neg.sub'
    ((integrable_finsetSum _ fun i _ =>
      integrable_sum_hermiteQuadratic_mul_maxwellian _ hP i).const_mul _)

/-- The moment of `g[a]` against a weight `P` of polynomial growth, in terms of the moments of `M`
against `P yₗ` and `P (yᵢ yⱼ − δᵢⱼ)`. -/
private theorem integral_mul_kineticCorrector_mul_maxwellian (b : Vec n → Vec n)
    (a : Vec n → ℝ) (Da : Vec n → Vec n) (x : Vec n) {P : Vec n → ℝ} (hP : PolyGrowth P) :
    ∫ y, P y * kineticCorrector b a Da (x, y) * maxwellian y =
      -∑ l, (Da x + a x • acceleration b x) l * (∫ y, P y * y l * maxwellian y)
        - (1 / 2) * a x * ∑ i, ∑ j,
          strainRate b x i j * ∫ y, P y * hermiteQuadratic y i j * maxwellian y := by
  have hI (i : Fin n) : ∫ y, ∑ j, strainRate b x i j * (P y * hermiteQuadratic y i j *
      maxwellian y) = ∑ j, strainRate b x i j * ∫ y, P y * hermiteQuadratic y i j *
      maxwellian y := by
    rw [integral_finsetSum _ fun j _ => (hP.mul (.hermite i j)).integrable.const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp_rw [mul_kineticCorrector_mul_maxwellian_eq b a Da x P]
  rw [integral_sub (integrable_sum_coord_mul_maxwellian _ hP).fun_neg
    ((integrable_finsetSum _ fun i _ =>
      integrable_sum_hermiteQuadratic_mul_maxwellian _ hP i).const_mul _),
    integral_neg, integral_const_mul,
    integral_finsetSum _ fun l _ => (hP.mul (.coord l)).integrable.const_mul _,
    integral_finsetSum _ fun i _ => integrable_sum_hermiteQuadratic_mul_maxwellian _ hP i]
  simp_rw [integral_const_mul, hI]

private theorem strainRate_comm (b : Vec n → Vec n) (x : Vec n) (i j : Fin n) :
    strainRate b x j i = strainRate b x i j := by
  simp only [strainRate, add_comm]

/-! ### The corrector moments -/

/-- The kinetic corrector has zero Gaussian average, `Π g[a] = 0`: the first identity of
`eq:g-corrector-moments` (l.1351–1359, proof l.1360–1366). -/
theorem maxwellianProjection_kineticCorrector (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) : maxwellianProjection (kineticCorrector b a Da) x = 0 := by
  have h := integral_mul_kineticCorrector_mul_maxwellian b a Da x (PolyGrowth.const 1)
  simp only [one_mul, integral_coord_mul_maxwellian, integral_hermiteQuadratic_mul_maxwellian,
    mul_zero, Finset.sum_const_zero, neg_zero, sub_zero] at h
  exact h

/-- The flux of the kinetic corrector, `∫ y M g[a] dy = −(∇_x a + c a)`: the second identity of
`eq:g-corrector-moments` (l.1351–1359, proof l.1360–1366). -/
theorem integral_maxwellian_mul_kineticCorrector_smul (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) :
    ∫ y : Vec n, (maxwellian y * kineticCorrector b a Da (x, y)) • y =
      -(Da x + a x • acceleration b x) := by
  have e (k : Fin n) :
      (fun y : Vec n => ((maxwellian y * kineticCorrector b a Da (x, y)) • y) k) =
        fun y => y k * kineticCorrector b a Da (x, y) * maxwellian y := by
    funext y
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hint (k : Fin n) :
      Integrable fun y : Vec n => ((maxwellian y * kineticCorrector b a Da (x, y)) • y) k := by
    rw [e k]
    exact integrable_mul_kineticCorrector_mul_maxwellian b a Da x (PolyGrowth.coord k)
  ext k
  rw [eval_integral_piLp hint k, e k,
    integral_mul_kineticCorrector_mul_maxwellian b a Da x (PolyGrowth.coord k)]
  simp only [integral_coord_mul_coord_mul_maxwellian,
    integral_coord_mul_hermiteQuadratic_mul_maxwellian, mul_zero, Finset.sum_const_zero,
    sub_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true, PiLp.neg_apply]

/-- The second velocity moments of the kinetic corrector, `∫ y ⊗ y M g[a] dy = −a S`, entrywise
`∫ yᵢ yⱼ M g[a] dy = −a Sᵢⱼ`: the third identity of `eq:g-corrector-moments` (l.1351–1359, proof
l.1360–1366, with the fourth-moment identity of l.1366). -/
theorem integral_coord_mul_coord_mul_maxwellian_mul_kineticCorrector (b : Vec n → Vec n)
    (a : Vec n → ℝ) (Da : Vec n → Vec n) (x : Vec n) (i j : Fin n) :
    ∫ y : Vec n, y i * y j * maxwellian y * kineticCorrector b a Da (x, y) =
      -(a x * strainRate b x i j) := by
  have e : (fun y : Vec n => y i * y j * maxwellian y * kineticCorrector b a Da (x, y)) =
      fun y => y i * y j * kineticCorrector b a Da (x, y) * maxwellian y := by
    funext y
    ring
  rw [e, integral_mul_kineticCorrector_mul_maxwellian b a Da x
    ((PolyGrowth.coord i).mul (.coord j))]
  simp only [integral_coord_mul_coord_mul_coord_mul_maxwellian,
    integral_coord_mul_coord_mul_hermiteQuadratic_mul_maxwellian, mul_zero,
    Finset.sum_const_zero, neg_zero, zero_sub, ite_and, mul_add, mul_ite, mul_one,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, strainRate_comm b x i j]
  ring

end StationaryKFP
