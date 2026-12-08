/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.CenteredVariables
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Gaussian.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The transport operator in centered variables

The two centered-variable forms of the transport operator `𝒯f = M⁻¹ ∇ₓ^{(v)}·(v M(y) f(x, y))`
of §3 of `main-ndim-projection.tex` (commit `1f1676f`, l.1120–1153), where `∇ₓ^{(v)}`
differentiates at fixed physical velocity `v = b(x) + y` and `∇ₓ` at fixed centered velocity `y`:

- `transportOperator_eq_decomposition` (graph node `eq:T-decomposition`, l.1130–1137, proof
  l.1142–1153): `𝒯f = (b + y)·∇ₓf − 𝓑·∇_y f + W f`;
- `transportOperator_eq` (graph node `eq:T`, l.1130–1134, proof l.1142–1151): for an
  incompressible `b`, `𝒯f = (b + y)·∇ₓf − M⁻¹ ∇_y·(M 𝓑 f)`.

Here `𝓑 = (D_x b)(b + y)` and `W = y·𝓑` are the transport coefficients of `eq:B-W-def`
(l.1120–1124), and `b` and `f` are of class `C¹`.

The proof is the computation of the source (l.1142–1153), with its two steps in the other order.
At the fixed velocity `v`, the divergence of `x' ↦ M(v − b(x')) f(x', v − b(x')) v` is the
derivative of `x' ↦ M(v − b(x')) f(x', v − b(x'))` along `v`. The chain rule
`eq:chain-rule-centered` (`gradient_comp_centering`, l.1142–1148) turns it into
`v·∇ₓ(Mf) − ((D_x b) v)·∇_y(Mf)`, and `(D_x b) v = 𝓑`. Expanding the velocity gradient with
`∇_y M = −yM` (l.1152) gives `M ((b + y)·∇ₓf − 𝓑·∇_y f + W f)`, which is `eq:T-decomposition`;
this step does not use `∇ₓ·b = 0`. Then `eq:T` follows from the product rule
`∇_y·(M𝓑f) = 𝓑·∇_y(Mf) + (∇_y·𝓑) M f` and `∇_y·𝓑 = tr(D_x b) = ∇ₓ·b = 0`
(`divergence_transportCoeff`, l.1150–1151). The source derives `eq:T` first and then expands it
into `eq:T-decomposition`, dropping `(∇_y·𝓑) M f` by the same incompressibility.
-/

public section

open scoped Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- The divergence of `x' ↦ Ψ(x') v` for a fixed vector `v` is the derivative of `Ψ` along `v`. -/
private theorem divergence_smul_const_eq_fderiv {Ψ : Vec n → ℝ} {x : Vec n}
    (hΨ : DifferentiableAt ℝ Ψ x) (v : Vec n) :
    divergence (fun x' => Ψ x' • v) x = fderiv ℝ Ψ x v := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [divergence, fderiv_smul_const hΨ]
  conv_rhs => rw [hv]
  simp [map_sum, mul_comm]

/-- The product rule `∇·(h F) = ∇h·F + h ∇·F` for the divergence. -/
private theorem divergence_smul_eq {h : Vec n → ℝ} {F : Vec n → Vec n} {y : Vec n}
    (hh : DifferentiableAt ℝ h y) (hF : DifferentiableAt ℝ F y) :
    divergence (fun y' => h y' • F y') y = fderiv ℝ h y (F y) + h y * divergence F y := by
  have hv : F y = ∑ i, F y i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [divergence, divergence, fderiv_fun_smul hh hF]
  conv_rhs => rw [hv]
  simp [map_sum, Finset.mul_sum, Finset.sum_add_distrib, mul_comm, add_comm]

/-- **The expanded form `eq:T-decomposition` of the transport operator** (graph node
`eq:T-decomposition`; `main-ndim-projection.tex` l.1130–1137, proof l.1142–1153): in centered
variables, `𝒯f = (b + y)·∇ₓf − 𝓑·∇_y f + W f`, where `∇ₓ` differentiates `f(x, y)` at fixed `y`
and `𝓑`, `W` are the transport coefficients of `eq:B-W-def`. The identity holds for every `C¹`
drift `b`; it does not need `∇ₓ·b = 0`. -/
theorem transportOperator_eq_decomposition {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (p : Vec n × Vec n) :
    transportOperator b f p =
      ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫
        - ⟪transportCoeff b p, ∇ (fun y => f (p.1, y)) p.2⟫ + transportWeight b p * f p := by
  obtain ⟨x, y⟩ := p
  have hbd : Differentiable ℝ b := hb.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hMd : Differentiable ℝ (maxwellian : Vec n → ℝ) :=
    contDiff_maxwellian.differentiable (by simp)
  have hφd : Differentiable ℝ fun q : Vec n × Vec n => maxwellian q.2 * f q :=
    (hMd.comp differentiable_snd).mul hfd
  have hvy : b x + y - b x = y := add_sub_cancel_left (b x) y
  have hu : DifferentiableAt ℝ (fun x' => b x + y - b x') x := (hbd x).const_sub _
  have hΨ : DifferentiableAt ℝ
      (fun x' => maxwellian (b x + y - b x') * f (x', b x + y - b x')) x :=
    ((hMd _).comp x hu).mul ((hfd _).comp x (differentiableAt_fun_id.prodMk hu))
  have hchain := gradient_comp_centering (φ := fun q : Vec n × Vec n => maxwellian q.2 * f q)
    (v := b x + y) (hbd x) (hφd _)
  simp only [hvy] at hchain
  have hfx : DifferentiableAt ℝ (fun x' => f (x', y)) x :=
    (hfd _).comp x (differentiableAt_fun_id.prodMk (differentiableAt_const _))
  have hfy : DifferentiableAt ℝ (fun y' => f (x, y')) y :=
    (hfd _).comp y ((differentiableAt_const _).prodMk differentiableAt_fun_id)
  have hMfx : fderiv ℝ (fun x' => maxwellian y * f (x', y)) x =
      maxwellian y • fderiv ℝ (fun x' => f (x', y)) x :=
    fderiv_const_mul hfx _
  have hMfy : fderiv ℝ (fun y' => maxwellian y' * f (x, y')) y =
      maxwellian y • fderiv ℝ (fun y' => f (x, y')) y
        + f (x, y) • (-(maxwellian y) • innerSL ℝ y) :=
    ((hasFDerivAt_maxwellian y).fun_mul hfy.hasFDerivAt).fderiv
  have e₁ : ⟪b x + y, ∇ (fun x' => f (x', y)) x⟫ = fderiv ℝ (fun x' => f (x', y)) x (b x + y) := by
    rw [real_inner_comm, inner_gradient_left]
  have e₂ : ⟪fderiv ℝ b x (b x + y), ∇ (fun y' => f (x, y')) y⟫ =
      fderiv ℝ (fun y' => f (x, y')) y (fderiv ℝ b x (b x + y)) := by
    rw [real_inner_comm, inner_gradient_left]
  simp only [transportOperator, transportCoeff, transportWeight]
  rw [divergence_smul_const_eq_fderiv hΨ, ← inner_gradient_left, hchain, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left, hMfx, hMfy,
    e₁, e₂]
  have hM := (maxwellian_pos y).ne'
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp
  ring

/-- **The divergence form `eq:T` of the transport operator** (graph node `eq:T`;
`main-ndim-projection.tex` l.1130–1134, proof l.1142–1151): for an incompressible `C¹` drift `b`,
in centered variables, `𝒯f = (b + y)·∇ₓf − M⁻¹ ∇_y·(M 𝓑 f)`, where `∇ₓ` differentiates `f(x, y)`
at fixed `y` and `𝓑` is the transport coefficient of `eq:B-W-def`. -/
theorem transportOperator_eq {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (p : Vec n × Vec n) :
    transportOperator b f p =
      ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫
        - (maxwellian p.2)⁻¹ *
            divergence (fun y => (maxwellian y * f (p.1, y)) • transportCoeff b (p.1, y)) p.2 := by
  rw [transportOperator_eq_decomposition hb hf p]
  obtain ⟨x, y⟩ := p
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfy : DifferentiableAt ℝ (fun y' => f (x, y')) y :=
    (hfd _).comp y ((differentiableAt_const _).prodMk differentiableAt_fun_id)
  have hh := (hasFDerivAt_maxwellian y).fun_mul hfy.hasFDerivAt
  have hB : HasFDerivAt (fun y' => transportCoeff b (x, y')) (fderiv ℝ b x) y :=
    (fderiv ℝ b x).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add (b x))
  have e₂ : ⟪transportCoeff b (x, y), ∇ (fun y' => f (x, y')) y⟫ =
      fderiv ℝ (fun y' => f (x, y')) y (transportCoeff b (x, y)) := by
    rw [real_inner_comm, inner_gradient_left]
  dsimp only
  rw [divergence_smul_eq hh.differentiableAt hB.differentiableAt, divergence_transportCoeff hb_div,
    hh.fderiv, e₂]
  have hM := (maxwellian_pos y).ne'
  simp only [transportWeight, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp
  ring

end StationaryKFP
