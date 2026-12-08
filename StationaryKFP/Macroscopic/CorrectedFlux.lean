/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs

/-!
# The corrected flux

The flux `F w − ε ∇ₓ w` that the acceleration corrected approximation `eq:approx` assigns to a
spatial density `w`, where `F = b − ε c` and `c = (D_x b) b` (`main-ndim-projection.tex`, commit
`1f1676f`, l.155–165). Equivalently it is `b w − ε (∇ₓ w + c w)`, the flux of l.2128–2129. For
`w = u_ε` it is the stationary flux `J_ε = F u_ε − ε ∇ₓ u_ε` of `lem:resolvent` (l.2030).

This is an internal definition, not part of the frozen surface.
-/

@[expose] public section

open scoped Gradient

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The corrected flux `F w − ε ∇ₓ w` of a spatial density `w`, where `F = b − ε c` is the
corrected drift. For `w = u_ε` it is the stationary flux `J_ε` of `lem:resolvent`. -/
def correctedFlux (b : Vec n → Vec n) (ε : ℝ) (w : Vec n → ℝ) (x : Vec n) : Vec n :=
  w x • correctedDrift b ε x - ε • ∇ w x

end StationaryKFP
