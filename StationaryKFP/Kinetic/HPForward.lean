/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Kinetic.HPRescaling
import StationaryKFP.Calculus.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The forward Hairer–Pavliotis operator under the rescaling

`hpForward b ε R x ξ` is the operator of the forward-equation conjunct of the hypothesis of the
frozen anchors `exists_isKineticStationaryDensity_of_hpDensity` and
`hpDensity_iff_exists_isKineticStationaryDensity` (ruling R8): the formal adjoint `L̃` of the
generator (2.3) of Hairer–Pavliotis 2004, with drift `b`, `τ = ε` and `σ = √(2ε)`, at `(x, ξ)`,
written as in that hypothesis. The definition agrees with the inline operator of the hypothesis up
to proof terms (instance arguments that Lean abstracts as auxiliary theorems), not as an
expression, so consumers move between the two by `show` or `exact`.

`stationaryKFPOperator_hpRescale` is the identity behind the change of variables of Appendix
`app:weighted-smoothness` (`main-ndim-projection.tex`, commit `1f1676f`, l.5415–5426): for `ε > 0`
and `C²` `R`, `stationaryKFPOperator b ε (hpRescale ε R) x v = -ε^{n/2} (L̃ R)(x, √ε v)`. It is the
forward counterpart of `hpGenerator_rescale` (`StationaryKFP.Kinetic.HPRescaling`), proved
directly: the left side of `eq:stationary-kfp` is minus the adjoint of the rescaled generator, and
`ε^{n/2}` is the Jacobian of the rescaling. No Lean lemma relates `hpForward` to `hpGenerator`:
that `hpForward` is the formal adjoint of (2.3) is a reading of its definition, term by term,
checked when the anchors of ruling R8 were approved.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The forward operator
`L̃ R = τ^{-1/2} (−∇ₓ·(ξ R) − ∇_ξ·(b(x) R)) + τ⁻¹ (∇_ξ·(ξ R) + (σ²/2) Δ_ξ R)` at `(x, ξ)`, with
`τ = ε` and `σ = √(2ε)`, written as in the hypothesis of the frozen anchors of ruling R8. -/
def hpForward (b : Vec n → Vec n) (ε : ℝ) (R : Vec n × Vec n → ℝ) (x ξ : Vec n) : ℝ :=
  (Real.sqrt ε)⁻¹ * (-divergence (fun x' => R (x', ξ) • ξ) x
      - divergence (fun ξ' => R (x, ξ') • b x) ξ)
    + ε⁻¹ * (divergence (fun ξ' => R (x, ξ') • ξ') ξ
      + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => R (x, ξ')) ξ)

/-- The divergence of a constant field vanishes. -/
private theorem divergence_const_field (c x : Vec n) :
    divergence (fun _ : Vec n => c) x = 0 := by
  simp [divergence]

/-- `∇·y = n`. -/
private theorem divergence_id_field (x : Vec n) : divergence (fun y : Vec n => y) x = n := by
  simp [divergence]

/-- `∇·(c − y) = −n`. -/
private theorem divergence_const_sub_field (c x : Vec n) :
    divergence (fun y : Vec n => c - y) x = -n := by
  have h : fderiv ℝ (fun y : Vec n => c - y) x = -ContinuousLinearMap.id ℝ (Vec n) :=
    ((hasFDerivAt_id x).const_sub c).fderiv
  simp [divergence, h]

/-- `∇·(f c) = ∂_c f` for a constant vector `c`. -/
private theorem divergence_smul_const_field {f : Vec n → ℝ} {x : Vec n}
    (hf : DifferentiableAt ℝ f x) (c : Vec n) :
    divergence (fun y => f y • c) x = fderiv ℝ f x c := by
  rw [divergence_smul (F := fun _ => c) hf (differentiableAt_const c), divergence_const_field,
    inner_gradient_right, conj_trivial, mul_zero, add_zero]

/-- `∇·(f y) = ∂_x f + n f` at `x`. -/
private theorem divergence_smul_id_field {f : Vec n → ℝ} {x : Vec n}
    (hf : DifferentiableAt ℝ f x) :
    divergence (fun y => f y • y) x = fderiv ℝ f x x + n * f x := by
  rw [divergence_smul (F := fun y => y) hf differentiableAt_id, divergence_id_field,
    inner_gradient_right, conj_trivial, mul_comm (f x)]

/-- `∇·(f (c − y)) = ∂_{c − x} f − n f` at `x`. -/
private theorem divergence_smul_const_sub_field {f : Vec n → ℝ} {x : Vec n}
    (hf : DifferentiableAt ℝ f x) (c : Vec n) :
    divergence (fun y => f y • (c - y)) x = fderiv ℝ f x (c - x) - n * f x := by
  rw [divergence_smul (F := fun y => c - y) hf
      ((differentiableAt_const c).sub differentiableAt_id),
    divergence_const_sub_field, inner_gradient_right, conj_trivial]
  ring

/-- The Laplacian of `w ↦ g(a w)` at `w` is `a² Δg(a w)`. -/
private theorem laplacian_comp_const_smul {g : Vec n → ℝ} (hg : ContDiff ℝ 2 g) (a : ℝ)
    (w : Vec n) : Δ (fun w => g (a • w)) w = a ^ 2 * Δ g (a • w) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_const_smul a hg, Finset.mul_sum]
  simp

/-- **The rescaling identity, with its constant.** For `ε > 0` and `C²` `R`, the left side of
`eq:stationary-kfp` at the rescaled density `ρ(x, v) = ε^{n/2} R(x, √ε v)` is `-ε^{n/2}` times the
forward Hairer–Pavliotis operator of `R` at `(x, √ε v)`. -/
theorem stationaryKFPOperator_hpRescale {b : Vec n → Vec n} {ε : ℝ} (hε : 0 < ε)
    {R : Vec n × Vec n → ℝ} (hR : ContDiff ℝ 2 R) (x v : Vec n) :
    stationaryKFPOperator b ε (hpRescale ε R) x v =
      -(ε ^ ((n : ℝ) / 2)) * hpForward b ε R x (Real.sqrt ε • v) := by
  have hσ : Real.sqrt (2 * ε) ^ 2 / 2 = ε := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  simp only [stationaryKFPOperator, hpForward, hpRescale, hσ]
  set s := Real.sqrt ε with hs_def
  set c := ε ^ ((n : ℝ) / 2) with hc_def
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hss : s ^ 2 = ε := Real.sq_sqrt hε.le
  -- the two slices of `R` through `(x, s v)`
  have hRx : ContDiff ℝ 2 (fun x' => R (x', s • v)) := hR.comp (contDiff_id.prodMk contDiff_const)
  have hRv : ContDiff ℝ 2 (fun ξ => R (x, ξ)) := hR.comp (contDiff_const.prodMk contDiff_id)
  have dRx : DifferentiableAt ℝ (fun x' => R (x', s • v)) x := hRx.differentiable (by simp) x
  have dRv : DifferentiableAt ℝ (fun ξ => R (x, ξ)) (s • v) := hRv.differentiable (by simp) _
  -- the velocity slice of the rescaled density
  have hgv : ContDiff ℝ 2 (fun w => R (x, s • w)) := hRv.comp (contDiff_id.const_smul s)
  have dgv : DifferentiableAt ℝ (fun w => R (x, s • w)) v := hgv.differentiable (by simp) v
  have fgv : fderiv ℝ (fun w => R (x, s • w)) v = s • fderiv ℝ (fun ξ => R (x, ξ)) (s • v) :=
    fderiv_comp_smul (f := fun ξ => R (x, ξ)) (x := v) s
  -- the three terms of `eq:stationary-kfp`
  have e1 : divergence (fun x' => (c * R (x', s • v)) • v) x =
      c * fderiv ℝ (fun x' => R (x', s • v)) x v := by
    rw [divergence_smul_const_field (dRx.const_mul c), fderiv_const_mul dRx]
    simp
  have e2 : divergence (fun v' => (c * R (x, s • v')) • (b x - v')) v =
      c * (s * fderiv ℝ (fun ξ => R (x, ξ)) (s • v) (b x - v)) - n * (c * R (x, s • v)) := by
    rw [divergence_smul_const_sub_field (dgv.const_mul c), fderiv_const_mul dgv, fgv]
    simp
  have e3 : Δ (fun v' => c * R (x, s • v')) v = c * (s ^ 2 * Δ (fun ξ => R (x, ξ)) (s • v)) := by
    have h := InnerProductSpace.laplacian_smul c (hgv.contDiffAt (x := v))
    simp only [Pi.smul_def, smul_eq_mul] at h
    rw [h, laplacian_comp_const_smul hRv s v]
  -- the three terms of the forward operator at `(x, s v)`
  have f1 : divergence (fun x' => R (x', s • v) • (s • v)) x =
      s * fderiv ℝ (fun x' => R (x', s • v)) x v := by
    rw [divergence_smul_const_field dRx, map_smul, smul_eq_mul]
  have f2 : divergence (fun ξ' => R (x, ξ') • b x) (s • v) =
      fderiv ℝ (fun ξ => R (x, ξ)) (s • v) (b x) :=
    divergence_smul_const_field dRv _
  have f3 : divergence (fun ξ' => R (x, ξ') • ξ') (s • v) =
      s * fderiv ℝ (fun ξ => R (x, ξ)) (s • v) v + n * R (x, s • v) := by
    rw [divergence_smul_id_field dRv, map_smul, smul_eq_mul]
  rw [e1, e2, e3, f1, f2, f3, map_sub, ← hss]
  field_simp
  ring

end StationaryKFP
