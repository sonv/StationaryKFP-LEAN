/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Approximation.TransportAdjoint

/-!
# The compact form and the symmetric part of the transport operator

Two identities of `lem:T-structure` in `main-ndim-projection.tex` (commit `1f1676f`) for the
transport operator `𝒯f = M⁻¹ ∇ₓ^{(v)}·(v M(y) f(x, y))` of §3 (l.1125–1129), in the centered
variables `(x, y)`, `y = v − b(x)`, where `∇ₓ` differentiates `f(x, y)` at fixed `y`:

- `transportOperator_eq_compact` (graph node `lem:T-structure#compact`, `eq:T-compact`;
  statement l.1181–1188, proof l.1228–1240): `𝒯f = (b + y)·(∇ₓf − (D_x b)^⊤(∇_y − y)f)`;
- `integral_transportOperator_mul_self` (graph node `lem:T-structure#symmetric-part`,
  `eq:T-symmetric-part`; statement l.1196–1202, proof l.1262–1269):
  `⟨𝒯f, f⟩_𝓗 = ½ ∫ W f² M dx dy`, where `𝓗 = L²(M(y) dx dy)`.

Here `𝓑 = (D_x b)(b + y)` and `W = y·𝓑` are the transport coefficients of `eq:B-W-def`
(l.1120–1124), and `(D_x b)^⊤` is the adjoint of the derivative of `b`.

The compact form regroups the expanded form `eq:T-decomposition`
(`transportOperator_eq_decomposition`, l.1130–1137) as the source does (l.1228–1240), by the two
instances `𝓑·∇_y f = (b + y)·(D_x b)^⊤∇_y f` and `W = (b + y)·(D_x b)^⊤y` of the defining
property of the adjoint; like `eq:T-decomposition`, it holds for `C¹` drifts `b`.

For the symmetric part, the compact form gives `(b + y)·(∇ₓf − (D_x b)^⊤∇_y f) = 𝒯f − W f`
pointwise, so the adjoint identity `eq:T-adjoint` (`integral_transportOperator_mul`, graph node
`lem:T-structure#adjoint`, l.1189–1195) with `g = f` reads
`⟨𝒯f, f⟩_𝓗 = −⟨𝒯f, f⟩_𝓗 + ⟨W f, f⟩_𝓗` (l.1262–1269). The source's premise "for which the
following integrals converge" (l.1181) is the integrability of `𝒯f · f` and `W f²` against
`M(y) dx dy`; the pairing of `eq:T-adjoint` with `g = f` is then integrable, since its integrand
is the difference of these two. Neither identity uses `∇ₓ·b = 0`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **The compact form `eq:T-compact` of the transport operator** (graph node
`lem:T-structure#compact`; `main-ndim-projection.tex` l.1181–1188, proof l.1228–1240): for `C¹`
`b` and `f`, in centered variables, `𝒯f = (b + y)·(∇ₓf − (D_x b)^⊤(∇_y − y)f)`, where `∇ₓ`
differentiates `f(x, y)` at fixed `y` and `(D_x b)^⊤` is the adjoint of the derivative of `b`. -/
theorem transportOperator_eq_compact {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (p : Vec n × Vec n) :
    transportOperator b f p =
      ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1
        - ContinuousLinearMap.adjoint (fderiv ℝ b p.1)
            (∇ (fun y => f (p.1, y)) p.2 - f p • p.2)⟫ := by
  rw [transportOperator_eq_decomposition hb hf p, map_sub, inner_sub_right, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, transportWeight, transportCoeff, real_inner_comm p.2]
  ring

/-- By the compact form, `f (b + y)·(∇ₓf − (D_x b)^⊤∇_y f) = 𝒯f · f − W f²`: the integrand of
the pairing in `eq:T-adjoint` with `g = f`. -/
private theorem mul_inner_eq_transportOperator_mul_sub {b : Vec n → Vec n}
    (hb : ContDiff ℝ 1 b) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (p : Vec n × Vec n) :
    f p * ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1
        - ContinuousLinearMap.adjoint (fderiv ℝ b p.1) (∇ (fun y => f (p.1, y)) p.2)⟫ =
      transportOperator b f p * f p - transportWeight b p * f p ^ 2 := by
  rw [transportOperator_eq_compact hb hf p, map_sub, inner_sub_right, inner_sub_right,
    inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, inner_smul_right, transportWeight, transportCoeff,
    real_inner_comm p.2]
  ring

/-- **The symmetric part of `𝒯`** (`eq:T-symmetric-part`, graph node
`lem:T-structure#symmetric-part`; `main-ndim-projection.tex` l.1196–1202, proof l.1262–1269):
for smooth `f` on `𝕋ⁿ × ℝⁿ` for which the integrals converge, `⟨𝒯f, f⟩_𝓗 = ½ ∫ W f² M dx dy`,
where `𝓗 = L²(M(y) dx dy)` and `W = y·(D_x b)(b + y)` is the transport weight of
`eq:B-W-def`. -/
theorem integral_transportOperator_mul_self {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_per : IsPeriodicInPosition f)
    (h₁ : Integrable (fun p => transportOperator b f p * f p) gaussianPhaseMeasure)
    (h₂ : Integrable (fun p => transportWeight b p * f p ^ 2) gaussianPhaseMeasure) :
    ∫ p, transportOperator b f p * f p ∂gaussianPhaseMeasure =
      (1 / 2) * ∫ p, transportWeight b p * f p ^ 2 ∂gaussianPhaseMeasure := by
  have key := mul_inner_eq_transportOperator_mul_sub (contDiff_infty.1 hb 1)
    (contDiff_infty.1 hf 1)
  have h₃ := (h₁.sub h₂).congr (Filter.Eventually.of_forall fun p => (key p).symm)
  have hadj := integral_transportOperator_mul hb hb_per hf hf hf_per hf_per h₁ h₃
  rw [funext key, integral_sub h₁ h₂] at hadj
  linarith

end StationaryKFP
