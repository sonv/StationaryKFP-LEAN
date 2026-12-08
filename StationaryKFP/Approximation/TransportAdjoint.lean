/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import StationaryKFP.Approximation.CenteredVariables
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Torus.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The adjoint identity for the transport operator

The adjoint identity `eq:T-adjoint` of `lem:T-structure` (graph node `lem:T-structure#adjoint`)
in `main-ndim-projection.tex` (commit `1f1676f`, statement l.1181–1195, proof l.1241–1260): for
smooth `f`, `g` on `𝕋ⁿ × ℝⁿ` for which the integrals converge,
`⟨𝒯f, g⟩_𝓗 = −⟨f, (b + y)·(∇ₓg − (D_x b)^⊤∇_y g)⟩_𝓗`.

The proof follows the source. In the physical variables `(x, v)`, `v = b(x) + y`, the Gaussian
weight is `M(y) = M_b(x, v)` and, by the definition of the transport operator (l.1125–1129),
`M(y) 𝒯f = v·∇ₓ^{(v)}Ψ` with `Ψ(x, v) = M_b(x, v) f(x, v − b(x))`, while the chain rule
`eq:chain-rule-centered` (l.1142–1148) gives `(b + y)·(∇ₓg − (D_x b)^⊤∇_y g) = v·∇ₓ^{(v)}G`
with `G(x, v) = g(x, v − b(x))`. The sum of the two integrands is therefore the derivative of the
periodic function `x ↦ Ψ G` along `v` at fixed `v`. The change of variables
`(x, v) ↦ (x, v − b(x))` has unit Jacobian (`measurePreserving_centering`), and Fubini reduces
the phase-space integral to cell integrals at fixed `v`, which vanish by integration by parts on
the torus (`integral_fderiv_eq_zero_of_isPeriodic`). As in the source proof, the identity does
not use `∇ₓ·b = 0`; it needs `b` smooth and periodic, `f`, `g` smooth and periodic in the
position, and the two integrals of `eq:T-adjoint` to converge.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- The divergence of `x' ↦ Ψ(x') v` for a fixed vector `v` is the derivative of `Ψ` along `v`. -/
private theorem divergence_smul_const {Ψ : Vec n → ℝ} {x : Vec n}
    (hΨ : DifferentiableAt ℝ Ψ x) (v : Vec n) :
    divergence (fun x' => Ψ x' • v) x = fderiv ℝ Ψ x v := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [divergence, fderiv_smul_const hΨ]
  conv_rhs => rw [hv]
  simp [map_sum, mul_comm]

/-- The pointwise identity behind `eq:T-adjoint`, at the centered point `(x, v − b(x))` of the
physical point `(x, v)`: `M(y)` times the sum of the two integrands is the derivative along `v`
of `x' ↦ M(v − b(x')) f(x', v − b(x')) g(x', v − b(x'))`. -/
private theorem maxwellian_mul_add_eq_fderiv {b : Vec n → Vec n} (hb : Differentiable ℝ b)
    {f g : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x v : Vec n) :
    maxwellian (v - b x) *
        (transportOperator b f (x, v - b x) * g (x, v - b x)
          + f (x, v - b x) * ⟪b x + (v - b x), ∇ (fun x' => g (x', v - b x)) x
            - ContinuousLinearMap.adjoint (fderiv ℝ b x) (∇ (fun y => g (x, y)) (v - b x))⟫) =
      fderiv ℝ (fun x' => maxwellian (v - b x') * f (x', v - b x') * g (x', v - b x')) x v := by
  have hv : b x + (v - b x) = v := add_sub_cancel (b x) v
  have hc : DifferentiableAt ℝ (fun x' => v - b x') x := (hb x).const_sub v
  have hpair : DifferentiableAt ℝ (fun x' => (x', v - b x')) x := differentiableAt_id.prodMk hc
  have hΨ : DifferentiableAt ℝ (fun x' => maxwellian (v - b x') * f (x', v - b x')) x :=
    ((contDiff_maxwellian.differentiable (by simp) _).comp x hc).mul ((hf _).comp x hpair)
  have hG : DifferentiableAt ℝ (fun x' => g (x', v - b x')) x := (hg _).comp x hpair
  have hT : transportOperator b f (x, v - b x) = (maxwellian (v - b x))⁻¹ *
      fderiv ℝ (fun x' => maxwellian (v - b x') * f (x', v - b x')) x v := by
    simp only [transportOperator, hv]
    rw [divergence_smul_const hΨ]
  rw [← gradient_comp_centering (v := v) (hb x) (hg _), hv, real_inner_comm, inner_gradient_left,
    hT, (hΨ.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
  have hM := (maxwellian_pos (v - b x)).ne'
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- A function `F` on `𝕋ⁿ × ℝⁿ` in centered variables, integrable against `M(y) dx dy`, has
integral zero if, in the physical variables, `M(v − b(x)) F(x, v − b(x)) = H(x, v)` where every
cell integral `∫ H(x, v) dx` at fixed `v` vanishes. -/
private theorem integral_eq_zero_of_centering {b : Vec n → Vec n} (hb : Measurable b)
    {F : Vec n × Vec n → ℝ} (hF : Integrable F gaussianPhaseMeasure) (H : Vec n × Vec n → ℝ)
    (hH : ∀ x v, maxwellian (v - b x) * F (x, v - b x) = H (x, v))
    (hH0 : ∀ v, ∫ x, H (x, v) ∂torusVolume = 0) :
    ∫ p, F p ∂gaussianPhaseMeasure = 0 := by
  have hM : Continuous (maxwellian : Vec n → ℝ) := contDiff_maxwellian.continuous
  have hdens : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
    ENNReal.measurable_ofReal.comp (hM.measurable.comp measurable_snd)
  have hfin : ∀ᵐ p ∂(phaseVolume : Measure (Vec n × Vec n)),
      ENNReal.ofReal (maxwellian p.2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal : ∀ p : Vec n × Vec n, (ENNReal.ofReal (maxwellian p.2)).toReal = maxwellian p.2 :=
    fun p => ENNReal.toReal_ofReal (maxwellian_pos p.2).le
  have hΦ : Integrable (fun p : Vec n × Vec n => maxwellian p.2 * F p) phaseVolume := by
    refine ((integrable_withDensity_iff hdens hfin).1 hF).congr
      (Eventually.of_forall fun p => ?_)
    simp only [hreal]
    ring
  have hS := measurePreserving_centering hb
  have hμ : (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
    rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ]
  have hHi : Integrable H (torusVolume.prod volume) := by
    have h := (hS.integrable_comp hΦ.aestronglyMeasurable).2 hΦ
    rw [hμ] at h
    exact h.congr (Eventually.of_forall fun p => hH p.1 p.2)
  calc ∫ p, F p ∂gaussianPhaseMeasure
      = ∫ p, maxwellian p.2 * F p ∂phaseVolume := by
        rw [integral_withDensity_eq_integral_toReal_smul hdens hfin]
        simp only [hreal, smul_eq_mul]
    _ = ∫ p, maxwellian (p.2 - b p.1) * F (p.1, p.2 - b p.1) ∂phaseVolume := by
        conv_lhs => rw [← hS.map_eq]
        exact integral_map hS.measurable.aemeasurable
          (hS.map_eq.symm ▸ hΦ.aestronglyMeasurable)
    _ = ∫ p, H p ∂(torusVolume.prod volume) := by
        rw [hμ]
        exact integral_congr_ae (Eventually.of_forall fun p => hH p.1 p.2)
    _ = 0 := by
        rw [integral_prod_symm H hHi]
        simp [hH0]

/-- **The adjoint identity for `𝒯`** (`eq:T-adjoint`, graph node `lem:T-structure#adjoint`,
`main-ndim-projection.tex` l.1181–1195, proof l.1241–1260): for smooth `f`, `g` on `𝕋ⁿ × ℝⁿ`
for which the two integrals converge,
`⟨𝒯f, g⟩_𝓗 = −⟨f, (b + y)·(∇ₓg − (D_x b)^⊤∇_y g)⟩_𝓗`, where `𝓗 = L²(M(y) dx dy)`. -/
theorem integral_transportOperator_mul {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {f g : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf_per : IsPeriodicInPosition f) (hg_per : IsPeriodicInPosition g)
    (h₁ : Integrable (fun p => transportOperator b f p * g p) gaussianPhaseMeasure)
    (h₂ : Integrable (fun p => f p * ⟪b p.1 + p.2, ∇ (fun x' => g (x', p.2)) p.1
        - ContinuousLinearMap.adjoint (fderiv ℝ b p.1) (∇ (fun y => g (p.1, y)) p.2)⟫)
      gaussianPhaseMeasure) :
    ∫ p, transportOperator b f p * g p ∂gaussianPhaseMeasure =
      -∫ p, f p * ⟪b p.1 + p.2, ∇ (fun x' => g (x', p.2)) p.1
        - ContinuousLinearMap.adjoint (fderiv ℝ b p.1) (∇ (fun y => g (p.1, y)) p.2)⟫
        ∂gaussianPhaseMeasure := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add h₁ h₂]
  refine integral_eq_zero_of_centering hb.continuous.measurable (h₁.add h₂)
    (fun q => fderiv ℝ (fun x' => maxwellian (q.2 - b x') * f (x', q.2 - b x') *
      g (x', q.2 - b x')) q.1 q.2)
    (fun x v => maxwellian_mul_add_eq_fderiv (hb.differentiable (by simp))
      (hf.differentiable (by simp)) (hg.differentiable (by simp)) x v) (fun v => ?_)
  have hc : ContDiff ℝ ∞ (fun x' => v - b x') := contDiff_const.sub hb
  have hpair : ContDiff ℝ ∞ (fun x' => (x', v - b x')) := contDiff_id.prodMk hc
  have hΘ : ContDiff ℝ ∞ (fun x' => maxwellian (v - b x') * f (x', v - b x') *
      g (x', v - b x')) :=
    ((contDiff_maxwellian.comp hc).mul (hf.comp hpair)).mul (hg.comp hpair)
  refine integral_fderiv_eq_zero_of_isPeriodic (contDiff_infty.1 hΘ 1) (fun z x => ?_) v
  simp only [hb_per z x, hf_per z x, hg_per z x]

end StationaryKFP
