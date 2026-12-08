/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs

/-!
# Polynomials in the velocity with smooth coefficients

The class of functions `f(x, y)` on `𝕋ⁿ × ℝⁿ` that are polynomials in the centered velocity `y`
with smooth coefficients in `x`, which the proof of `lem:stationary-kinetic-smoothness` uses
(`main-ndim-projection.tex`, commit `1f1676f`, l.1608–1611; graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`). A coefficient is a smooth
function on `𝕋ⁿ`, that is, a smooth `ℤⁿ`-periodic function on `ℝⁿ`.

This is an internal definition, not part of the frozen surface.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- `f(x, y)` is a polynomial in the centered velocity `y` with smooth coefficients in `x`
(l.1608–1611): a finite sum `f(x, y) = ∑ⱼ cⱼ(x) y^{βⱼ}` of monomials `y^β = ∏ᵢ yᵢ^{βᵢ}`, where
each coefficient `cⱼ` is smooth and `ℤⁿ`-periodic and each `βⱼ` is a multi-index. -/
def IsVelocityPolynomial (f : Vec n × Vec n → ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Vec n → ℝ) (β : Fin m → Fin n → ℕ),
    (∀ j, ContDiff ℝ ∞ (c j) ∧ IsPeriodic (c j)) ∧
      ∀ p : Vec n × Vec n, f p = ∑ j, c j p.1 * ∏ i, p.2 i ^ β j i

end StationaryKFP
