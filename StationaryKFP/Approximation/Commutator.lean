/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic

/-!
# Position derivatives and the transport commutator

Two objects of Step 1 of the proof of `lem:smooth-microscopic-x-regularity` in
`main-ndim-projection.tex` (commit `1f1676f`, l.2521–2543):

- the position derivative `h_k = ∂_{x_k} h` of a function `h(x, y)` on `𝕋ⁿ × ℝⁿ`, taken at fixed
  centered velocity `y` (l.2522);
- the expanded commutator
  `[∂_k, 𝒯] h = (∂_k b)·∇_x h − (∂_k 𝓑)·∇_y h + (∂_k W) h` of
  `eq:x-transport-commutator-expanded` (l.2533–2543), with `𝓑` and `W` from `eq:B-W-def`.

These are internal definitions, not part of the frozen surface. That `transportCommutator` is the
commutator `∂_k 𝒯 − 𝒯 ∂_k` for smooth `b` and `h` is the theorem
`positionPartial_transportOperator` of `StationaryKFP.Kinetic.PositionDerivative`.
-/

@[expose] public section

open scoped Gradient RealInnerProductSpace

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The position derivative `∂_{x_k} f` of a function `f(x, y)` on `𝕋ⁿ × ℝⁿ`, taken at fixed
centered velocity `y`. -/
def positionPartial (k : Fin n) (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  fderiv ℝ (fun x' => f (x', p.2)) p.1 (EuclideanSpace.single k 1)

/-- The expanded commutator `[∂_k, 𝒯] h = (∂_k b)·∇_x h − (∂_k 𝓑)·∇_y h + (∂_k W) h` of
`eq:x-transport-commutator-expanded`. Here `∂_k b = ∂b/∂x_k`, and `∂_k 𝓑` and `∂_k W` are the
position derivatives of the transport coefficient `𝓑` and the transport weight `W` at fixed
centered velocity. -/
def transportCommutator (b : Vec n → Vec n) (k : Fin n) (h : Vec n × Vec n → ℝ)
    (p : Vec n × Vec n) : ℝ :=
  ⟪fderiv ℝ b p.1 (EuclideanSpace.single k 1), ∇ (fun x' => h (x', p.2)) p.1⟫
    - ⟪fderiv ℝ (fun x' => transportCoeff b (x', p.2)) p.1 (EuclideanSpace.single k 1),
        ∇ (fun y => h (p.1, y)) p.2⟫
    + fderiv ℝ (fun x' => transportWeight b (x', p.2)) p.1 (EuclideanSpace.single k 1) * h p

end StationaryKFP
