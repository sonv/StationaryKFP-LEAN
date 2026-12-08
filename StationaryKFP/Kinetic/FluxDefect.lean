/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic

/-!
# The flux defect

The flux defect of §5 of `main-ndim-projection.tex` (commit `1f1676f`; graph node
`eq:flux-defect`, l.2117–2125):
`𝒟_ε = ∫_{ℝⁿ} y r M dy + ε (∇ₓq + c q)`, where `q = Π h` and `r = (I − Π) h`.
Here `h(x, y)` is a function on `𝕋ⁿ × ℝⁿ` in centered variables, and `c = (D_x b) b`.

By `eq:T-projection`, `b q + ∫ y r M dy` is the kinetic flux `∫ (b + y) h M dy` of `h`. The
corrected approximation assigns the flux `b q − ε (∇ₓq + c q)` to the density `q`, and `𝒟_ε` is
the difference of these two fluxes (l.2126–2130).

This is an internal definition, not part of the frozen surface. The splitting is written inline:
`q = Π h` is `maxwellianProjection h`, a function of `x` alone, and `r = (I − Π) h` is
`fun p => h p - maxwellianProjection h p.1`.
-/

@[expose] public section

open MeasureTheory
open scoped Gradient

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The flux defect `𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)` of `eq:flux-defect`, a vector field on
`𝕋ⁿ`. Here `q = Π h`, `r = (I − Π) h = h − q`, and `c = (D_x b) b` is the acceleration. -/
def fluxDefect (b : Vec n → Vec n) (ε : ℝ) (h : Vec n × Vec n → ℝ) (x : Vec n) : Vec n :=
  (∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y)
    + ε • (∇ (maxwellianProjection h) x + maxwellianProjection h x • acceleration b x)

end StationaryKFP
