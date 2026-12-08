/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs

/-!
# Centered variables: the objects of §3

The objects that §3 (`sec:approximation`) of `main-ndim-projection.tex` (commit `1f1676f`) uses in
the centered variables `(x, y)`, `y = v − b(x)`:

- the Ornstein–Uhlenbeck operator `L = Δ_y − y·∇_y` and the Maxwellian projection
  `Π f(x) = ∫ f(x, y) M(y) dy` (graph node `sec:approximation#projection`, l.1082–1086);
- the Jacobian `(D_x b)_{ij} = ∂_j b_i` and the strain-rate tensor `S = ½(D_x b + (D_x b)^⊤)`
  (l.339);
- the kinetic corrector `g[a] = −y·(∇_x a + c a) − ½ a (y⊗y − Id) : S` (`eq:intro-corrector`,
  l.334–338);
- the transport coefficients `𝓑 = (D_x b)(b + y)` and `W = y·𝓑` (`eq:B-W-def`, l.1120–1124).

These are internal definitions, not part of the frozen surface. Functions on `𝕋ⁿ × ℝⁿ` in centered
variables are functions of `p = (x, y) : ℝⁿ × ℝⁿ`, as for `centeredProfile`.

The corrector takes the gradient of `a` as a separate argument `Da`, as `h1Norm` does: `Da = ∇ a`
for a smooth density `a` (l.1312), and the weak gradient for `a ∈ H¹(𝕋ⁿ)`
(`lem:corrector-coercivity`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The Ornstein–Uhlenbeck operator `L = Δ_y − y·∇_y`, acting in the centered velocity `y` of a
function `f(x, y)` on `𝕋ⁿ × ℝⁿ`. -/
def ornsteinUhlenbeck (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  Δ (fun y => f (p.1, y)) p.2 - ⟪p.2, ∇ (fun y => f (p.1, y)) p.2⟫

/-- The Maxwellian projection `Π f(x) = ∫ f(x, y) M(y) dy`, the Gaussian average in `y`. -/
def maxwellianProjection (f : Vec n × Vec n → ℝ) (x : Vec n) : ℝ :=
  ∫ y, f (x, y) * maxwellian y

/-- The entry `(D_x b)_{ij} = ∂_j b_i` of the Jacobian of `b` at `x`. -/
def jacobianEntry (b : Vec n → Vec n) (x : Vec n) (i j : Fin n) : ℝ :=
  fderiv ℝ b x (EuclideanSpace.single j 1) i

/-- The strain-rate tensor `S = ½ (D_x b + (D_x b)^⊤)` of `b` at `x`. -/
def strainRate (b : Vec n → Vec n) (x : Vec n) (i j : Fin n) : ℝ :=
  (jacobianEntry b x i j + jacobianEntry b x j i) / 2

/-- The entry `(y ⊗ y − Id)_{ij} = y_i y_j − δ_{ij}`, a Hermite polynomial of degree two. -/
def hermiteQuadratic (y : Vec n) (i j : Fin n) : ℝ :=
  y i * y j - if i = j then 1 else 0

/-- The kinetic corrector `g[a] = −y·(∇_x a + c a) − ½ a (y⊗y − Id) : S` of `eq:intro-corrector`,
in centered variables `(x, y)`, where `Da` is the gradient of `a` and the colon is the Frobenius
product. In the physical variables it is evaluated at `y = v − b(x)`. -/
def kineticCorrector (b : Vec n → Vec n) (a : Vec n → ℝ) (Da : Vec n → Vec n)
    (p : Vec n × Vec n) : ℝ :=
  -⟪p.2, Da p.1 + a p.1 • acceleration b p.1⟫
    - (1 / 2) * a p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j

/-- The transport coefficient `𝓑(x, y) = (D_x b)(b + y)` of `eq:B-W-def`. -/
def transportCoeff (b : Vec n → Vec n) (p : Vec n × Vec n) : Vec n :=
  fderiv ℝ b p.1 (b p.1 + p.2)

/-- The transport weight `W(x, y) = y·𝓑(x, y)` of `eq:B-W-def`. -/
def transportWeight (b : Vec n → Vec n) (p : Vec n × Vec n) : ℝ :=
  ⟪p.2, transportCoeff b p⟫

end StationaryKFP
