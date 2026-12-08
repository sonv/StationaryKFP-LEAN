/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Centered variables: unit Jacobian and the chain rule

Two facts about the centered velocity `y = v − b(x)` of §3 (`sec:approximation`) of
`main-ndim-projection.tex` (commit `1f1676f`, l.1074–1097 and l.1142–1148):

- `measurePreserving_centering` (graph node `sec:approximation#centered-change-of-variables`,
  l.1095): the change of variables `(x, v) ↦ (x, v − b(x))` has unit Jacobian, that is, it
  preserves the phase-space measure `dx dv` on `𝕋ⁿ × ℝⁿ`;
- `gradient_comp_centering` (graph node `eq:chain-rule-centered`, l.1142–1148): the chain rule
  `∇ₓ^{(v)} = ∇ₓ − (D_x b)^⊤ ∇_y` for a function `φ(x, y)` read in the physical variables
  `(x, v)`, where `∇ₓ^{(v)}` differentiates at fixed `v` and `∇ₓ` at fixed `y`.

The shear is a skew product over the identity whose fibre maps `v ↦ v − b(x)` are translations
of `ℝⁿ`, so it preserves Lebesgue measure on `ℝⁿ × ℝⁿ`. It fixes the position, so the preimage of
the cell `(0,1)ⁿ × ℝⁿ` is the cell itself, and it also preserves the restriction to the cell. The
transpose `(D_x b)^⊤` is the adjoint of `D_x b`, characterized by inner products.
-/

public section

open MeasureTheory Filter Set
open scoped Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- The open unit cube is measurable. -/
private theorem measurableSet_unitCube : MeasurableSet (unitCube : Set (Vec n)) := by
  have h : (unitCube : Set (Vec n)) = WithLp.ofLp ⁻¹' Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [h]
  exact (WithLp.measurable_ofLp 2 _) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

/-- The shear `(x, v) ↦ (x, v − b(x))` preserves Lebesgue measure on `ℝⁿ × ℝⁿ`: it is a skew
product over the identity whose fibre maps are translations. -/
private theorem measurePreserving_centering_volume {b : Vec n → Vec n} (hb : Measurable b) :
    MeasurePreserving (fun p : Vec n × Vec n => (p.1, p.2 - b p.1)) volume volume :=
  (MeasurePreserving.id volume).skew_product (g := fun x y => y - b x)
    (measurable_snd.sub (hb.comp measurable_fst))
    (Eventually.of_forall fun x => (measurePreserving_sub_right volume (b x)).map_eq)

/-- The change of variables `(x, v) ↦ (x, v − b(x))` has unit Jacobian (graph node
`sec:approximation#centered-change-of-variables`, l.1095 of `main-ndim-projection.tex`): it
preserves the phase-space measure `dx dv` on `𝕋ⁿ × ℝⁿ`, so `dx dv = dx dy` under `y = v − b(x)`. -/
theorem measurePreserving_centering {b : Vec n → Vec n} (hb : Measurable b) :
    MeasurePreserving (fun p : Vec n × Vec n => (p.1, p.2 - b p.1)) phaseVolume phaseVolume := by
  have h := (measurePreserving_centering_volume hb).restrict_preimage
    (measurableSet_unitCube.prod MeasurableSet.univ)
  have hpre : (fun p : Vec n × Vec n => (p.1, p.2 - b p.1)) ⁻¹' (unitCube ×ˢ univ) =
      unitCube ×ˢ univ := by
    ext p; simp
  rwa [hpre] at h

/-- The chain rule `eq:chain-rule-centered` (l.1142–1148 of `main-ndim-projection.tex`),
`∇ₓ^{(v)} = ∇ₓ − (D_x b)^⊤ ∇_y` with `y = v − b(x)`: the gradient in `x` at fixed physical
velocity `v` of `φ(x, v − b(x))` is `∇ₓφ − (D_x b)^⊤ ∇_y φ` at `(x, v − b(x))`, where `∇ₓ`
differentiates `φ(x, y)` at fixed `y`. -/
theorem gradient_comp_centering {b : Vec n → Vec n} {φ : Vec n × Vec n → ℝ} {x v : Vec n}
    (hb : DifferentiableAt ℝ b x) (hφ : DifferentiableAt ℝ φ (x, v - b x)) :
    ∇ (fun x' => φ (x', v - b x')) x =
      ∇ (fun x' => φ (x', v - b x)) x
        - ContinuousLinearMap.adjoint (fderiv ℝ b x) (∇ (fun y => φ (x, y)) (v - b x)) := by
  set D := fderiv ℝ φ (x, v - b x)
  have hD : HasFDerivAt φ D (x, v - b x) := hφ.hasFDerivAt
  have h₁ : HasFDerivAt (fun x' => φ (x', v - b x'))
      (D.comp ((ContinuousLinearMap.id ℝ (Vec n)).prod (-fderiv ℝ b x))) x :=
    hD.comp x ((hasFDerivAt_id x).prodMk (hb.hasFDerivAt.const_sub v))
  have h₂ : HasFDerivAt (fun x' => φ (x', v - b x))
      (D.comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
    hD.comp x (hasFDerivAt_prodMk_left x (v - b x))
  have h₃ : HasFDerivAt (fun y => φ (x, y))
      (D.comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) (v - b x) :=
    hD.comp (v - b x) (hasFDerivAt_prodMk_right x (v - b x))
  refine ext_inner_right ℝ fun h => ?_
  rw [inner_gradient_left, h₁.fderiv, inner_sub_left, inner_gradient_left, h₂.fderiv,
    ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, h₃.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  ext <;> simp

end StationaryKFP
