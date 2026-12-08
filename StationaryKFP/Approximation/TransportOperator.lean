/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic

/-!
# The transport operator

The transport operator `𝒯` of §3 of `main-ndim-projection.tex` (commit `1f1676f`; graph node
`sec:approximation#transport-operator`, l.1125–1129), defined by conjugating free transport:
`𝒯f = M⁻¹ ∇ₓ^{(v)}·(v M(y) f(x, y))`, where `∇ₓ^{(v)}` differentiates in `x` at fixed physical
velocity `v = b(x) + y`. At fixed `v`, `y = v − b(x′)` moves with `x′`.

This is an internal definition, not part of the frozen surface. Its centered-variable forms
`eq:T` and `eq:T-decomposition` are theorems.
-/

@[expose] public section

open scoped Gradient RealInnerProductSpace

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The transport operator `𝒯f = M⁻¹ ∇ₓ^{(v)}·(v M(y) f(x, y))` at the centered point
`p = (x, y)`: the divergence in `x′` is taken at the fixed physical velocity `v = b(x) + y`, and
the centered velocity of `x′` is `v − b(x′)`. -/
def transportOperator (b : Vec n → Vec n) (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  (maxwellian p.2)⁻¹ *
    divergence (fun x' => (maxwellian (b p.1 + p.2 - b x') * f (x', b p.1 + p.2 - b x')) •
      (b p.1 + p.2)) p.1

end StationaryKFP
