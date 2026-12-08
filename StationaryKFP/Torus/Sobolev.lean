/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs

/-!
# Weak operators and the dual norm on `H¹(𝕋ⁿ)`

The weak transport and diffusion operators of `eq:weak-operators` and the dual norm `‖·‖_{H⁻¹}` of
`sec:notation#function-spaces` in `main-ndim-projection.tex` (commit `1f1676f`, l.648–672):
for `w, φ ∈ H¹(𝕋ⁿ)`,
`⟨b·∇ₓw, φ⟩ = −∫ w b·∇ₓφ dx`, `⟨Gw, φ⟩ = −∫ (∇ₓw + c w)·∇ₓφ dx`, and
`‖ℓ‖_{H⁻¹} = sup {|⟨ℓ, φ⟩| : φ ∈ H¹, ‖φ‖_{H¹} ≤ 1}`.

As in `StationaryKFP.Defs`, an element of `H¹(𝕋ⁿ)` is a pair `(φ, Dφ)` with
`IsPeriodicH1With φ Dφ`, so a functional on `H¹` is a function of such pairs. These are the
pairings of `IsTransportCorrector`. These are internal definitions, not part of the frozen surface.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The weak transport operator of `eq:weak-operators`: `⟨b·∇ₓw, φ⟩ = −∫ w b·∇ₓφ dx`, where
`Dφ` is the gradient of `φ`. The pairing involves `φ` only through `Dφ`. -/
def weakTransport (b : Vec n → Vec n) (w : Vec n → ℝ) (_φ : Vec n → ℝ) (Dφ : Vec n → Vec n) :
    ℝ :=
  -∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume

/-- The weak diffusion operator of `eq:weak-operators`: `⟨Gw, φ⟩ = −∫ (∇ₓw + c w)·∇ₓφ dx`, where
`Dw` and `Dφ` are the gradients of `w` and `φ` and `c = (D_x b) b`. The pairing involves `φ`
only through `Dφ`. -/
def weakDiffusion (b : Vec n → Vec n) (w : Vec n → ℝ) (Dw : Vec n → Vec n) (_φ : Vec n → ℝ)
    (Dφ : Vec n → Vec n) : ℝ :=
  -∫ x, ⟪Dw x + w x • acceleration b x, Dφ x⟫ ∂torusVolume

/-- The dual norm `‖ℓ‖_{H⁻¹} = sup {|⟨ℓ, φ⟩| : φ ∈ H¹(𝕋ⁿ), ‖φ‖_{H¹} ≤ 1}` of
`sec:notation#function-spaces`, for a functional `ℓ` given by its pairing `ℓ φ Dφ` with the
`H¹` pairs `(φ, Dφ)`. -/
def hMinusOneNorm (ℓ : (Vec n → ℝ) → (Vec n → Vec n) → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) (_ : IsPeriodicH1With φ Dφ) (_ : h1Norm φ Dφ ≤ 1),
    ‖ℓ φ Dφ‖ₑ

end StationaryKFP
