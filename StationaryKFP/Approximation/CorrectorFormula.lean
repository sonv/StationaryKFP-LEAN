/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic

/-!
# The kinetic corrector written with the Jacobian

Graph node `eq:corrector-formula` of `main-ndim-projection.tex` (commit `1f1676f`, display
l.1343–1348, agreement remark l.1349–1350): the kinetic corrector of `eq:intro-corrector`
(l.334–342), `g[a] = −y·(∇_x a + c a) − ½ a (y⊗y − Id) : S` with the strain-rate tensor
`S = ½ (D_x b + (D_x b)^⊤)`, can be written with the Jacobian `D_x b` in place of `S`:
`g[a] = −y·(∇_x a + c a) − ½ a (y⊗y − Id) : D_x b`.

Only the symmetric part `S` of `D_x b` enters the quadratic term: the matrix `y⊗y − Id` is
symmetric, so its Frobenius product with `(D_x b)^⊤` equals its product with `D_x b`. The identity
is pointwise algebra, so it holds for arbitrary `b`, `a` and `Da`; it uses neither the smoothness
of the density `a` (l.1312), nor Gaussian moments, nor incompressibility.
-/

public section

open scoped RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- The Hermite matrix `y⊗y − Id` is symmetric. -/
private theorem hermiteQuadratic_comm (y : Vec n) (i j : Fin n) :
    hermiteQuadratic y i j = hermiteQuadratic y j i := by
  rw [hermiteQuadratic, hermiteQuadratic, mul_comm (y i), if_congr eq_comm rfl rfl]

/-- The Frobenius product of the symmetric matrix `y⊗y − Id` with the strain-rate tensor `S`
equals its Frobenius product with the Jacobian `D_x b`. -/
private theorem sum_hermiteQuadratic_mul_strainRate (b : Vec n → Vec n) (x y : Vec n) :
    ∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j =
      ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j := by
  have hswap : ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x j i =
      ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hermiteQuadratic_comm]
  calc ∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j
      = (∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j
          + ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x j i) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [strainRate]
        ring
    _ = ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j := by
        rw [hswap]
        ring

/-- **The kinetic corrector written with `D_x b`** (graph node `eq:corrector-formula`,
`main-ndim-projection.tex` l.1343–1348, with the agreement remark l.1349–1350):
`g[a] = −y·(∇_x a + c a) − ½ a (y⊗y − Id) : D_x b`, where `(D_x b)ᵢⱼ = ∂ⱼbᵢ` is
`jacobianEntry`. Only the symmetric part `S` of `D_x b` enters the quadratic term, so this agrees
with the definition `eq:intro-corrector` (l.334–342) of `kineticCorrector`. -/
theorem kineticCorrector_eq_jacobian (b : Vec n → Vec n) (a : Vec n → ℝ) (Da : Vec n → Vec n)
    (p : Vec n × Vec n) :
    kineticCorrector b a Da p =
      -⟪p.2, Da p.1 + a p.1 • acceleration b p.1⟫
        - (1 / 2) * a p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * jacobianEntry b p.1 i j := by
  rw [kineticCorrector, sum_hermiteQuadratic_mul_strainRate]

end StationaryKFP
