/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Approximation.CenteredEquation
import StationaryKFP.Approximation.TransportCompact
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.DifferentiatedEnergy
import StationaryKFP.Kinetic.OrnsteinUhlenbeckEnergy
import StationaryKFP.Macroscopic.ConstantFlowUniqueness
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice

/-!
# Constant flows: the normalized kinetic stationary density is `M_b`

Graph node `thm:intro-weighted-L2#constant-b` of `main-ndim-projection.tex` (commit `1f1676f`): the
constant-flow clause of Theorem `thm:intro-weighted-L2`. For constant `b`, `ρ_∞^ε = M_b`,
`u_∞^ε ≡ 1` and the error `ρ_∞^ε − M_b u_∞^ε` vanishes identically (statement l.304–305, proof
l.3738–3741), for the equations `eq:stationary-kfp` (l.221–226) and `eq:stationary-approx`
(l.228–231) and the local equilibria of l.268–270.

The source identifies `ρ_∞^ε` with `M_b` and `u_∞^ε` with `1` by uniqueness of the normalized
solutions (graph nodes `app:weighted-smoothness#kfp-unique` and
`sec:intro.stationary-densities#approx-unique`). This module proves the conclusion by an energy
identity instead, for every `ε > 0`, every normalized solution `ρ` whose centered profile lies in
`𝒮_M` (the premise of author ruling R1) and every normalized `u`
(`StationaryKFP.Macroscopic.ConstantFlowUniqueness`).

For `b ≡ b₀` the centered profile `φ(x, y) = ρ(x, b₀ + y) / M(y)` solves `𝒯φ = ε⁻¹ Lφ`
(`eq:phi`), and the transport weight `W = y·(D_x b)(b + y)` vanishes, so the symmetric part of the
transport operator gives `⟨𝒯φ, φ⟩_𝓗 = ½ ∫ W φ² M = 0`. The energy identity of `L` then gives
`‖∇_y φ‖²_𝓗 = −⟨Lφ, φ⟩_𝓗 = −ε ⟨𝒯φ, φ⟩_𝓗 = 0`. By continuity, positivity of `M` and periodicity in
`x`, `∇_y φ ≡ 0`, so `φ(x, y) = a(x)`. Then `Lφ = 0`, hence `𝒯φ(x, y) = (b₀ + y)·∇a(x) = 0` for all
`y`, so `∇a ≡ 0` and `φ` is a constant `c`. Thus `ρ = c M_b`, and the mass condition gives `c = 1`.

The velocity-gradient helpers are private copies of those of
`StationaryKFP.Kinetic.DifferentiatedEnergy`, and the mass of `M_b` is computed as in
`StationaryKFP.Examples.ConstantFlow`.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Velocity gradients -/

/-- The derivative of `y' ↦ F(x, y')` is the derivative of `F` in the `y`-directions. -/
private theorem hasFDerivAt_fiber_snd {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
  hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

/-- `|∇_y f| ≤ ‖Df‖`. -/
private theorem norm_gradient_fiber_snd_le {f : Vec n × Vec n → ℝ} (hf : Differentiable ℝ f)
    (p : Vec n × Vec n) : ‖∇ (fun y => f (p.1, y)) p.2‖ ≤ ‖fderiv ℝ f p‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_fiber_snd (hf p)).fderiv]
  calc ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))‖
      ≤ ‖fderiv ℝ f p‖ * ‖ContinuousLinearMap.inr ℝ (Vec n) (Vec n)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f p‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inr_le_one ℝ (Vec n) (Vec n)
    _ = ‖fderiv ℝ f p‖ := mul_one _

/-- The velocity gradient of a `C¹` function is continuous on the phase space. -/
private theorem continuous_gradient_fiber_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : Vec n × Vec n => ∇ (fun y => f (p.1, y)) p.2 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  simp only [gradient, fun p : Vec n × Vec n => (hasFDerivAt_fiber_snd (hd p)).fderiv]
  exact (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- `‖∇_y f‖²_𝓗` converges for `f ∈ 𝒮_M`, since `|∇_y f| ≤ ‖Df‖ ∈ 𝓗`. -/
private theorem integrable_norm_gradient_fiber_sq {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    Integrable (fun p => ‖∇ (fun y => f (p.1, y)) p.2‖ ^ 2) gaussianPhaseMeasure := by
  obtain ⟨hs, -, hL⟩ := hf
  have h1 : MemLp (fun p => ‖fderiv ℝ f p‖) 2 gaussianPhaseMeasure := by simpa using hL 0 1
  refine (h1.integrable_mul h1).mono'
    ((continuous_gradient_fiber_snd (contDiff_infty.1 hs 1)).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hg := norm_gradient_fiber_snd_le (hs.differentiable (by simp)) p
  simp only [Pi.mul_apply, norm_pow, norm_norm]
  rw [sq]
  exact mul_le_mul hg hg (norm_nonneg _) (norm_nonneg _)

/-- A differentiable function whose gradient vanishes everywhere is constant. -/
private theorem eq_of_forall_gradient_eq_zero {w : Vec n → ℝ} (hw : Differentiable ℝ w)
    (h : ∀ x, ∇ w x = 0) (x y : Vec n) : w x = w y := by
  refine is_const_of_fderiv_eq_zero hw (fun z => ?_) x y
  ext v
  rw [← inner_gradient_left, h z, inner_zero_left, zero_apply]

/-! ## The centered profile of a constant flow -/

/-- **The kinetic energy identity for a constant flow.** For `b ≡ b₀` and `ε > 0`, a profile
`φ ∈ 𝒮_M` that solves the centered equation `𝒯φ − ε⁻¹ Lφ = 0` (`eq:phi`) is constant. -/
private theorem eq_const_of_transportOperator_sub_ornsteinUhlenbeck {b₀ : Vec n} {ε : ℝ}
    (hε : 0 < ε) {φ : Vec n × Vec n → ℝ} (hφ : MemSM φ)
    (hcent : ∀ p, transportOperator (fun _ => b₀) φ p - ε⁻¹ * ornsteinUhlenbeck φ p = 0)
    (p : Vec n × Vec n) : φ p = φ (0, 0) := by
  have hb : ContDiff ℝ ∞ (fun _ : Vec n => b₀) := contDiff_const
  have hb_per : IsPeriodic (fun _ : Vec n => b₀) := fun _ _ => rfl
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  -- The transport weight of a constant flow vanishes, so `⟨𝒯φ, φ⟩_𝓗 = ½ ∫ W φ² M = 0`.
  have hW : ∀ p, transportWeight (fun _ : Vec n => b₀) p = 0 := fun p => by
    simp [transportWeight, transportCoeff]
  have hT : ∫ p, transportOperator (fun _ => b₀) φ p * φ p ∂gaussianPhaseMeasure = 0 := by
    have h₂ : Integrable (fun p => transportWeight (fun _ : Vec n => b₀) p * φ p ^ 2)
        gaussianPhaseMeasure := by
      simp only [hW, zero_mul]
      exact integrable_zero _ _ _
    rw [integral_transportOperator_mul_self hb hb_per hφ.1 hφ.2.1
      (integrable_transportOperator_mul_self hb hb_per hφ) h₂]
    simp [hW]
  -- `Lφ = ε 𝒯φ`, so `‖∇_y φ‖²_𝓗 = −⟨Lφ, φ⟩_𝓗 = −ε ⟨𝒯φ, φ⟩_𝓗 = 0`.
  have hL : ∀ p, ornsteinUhlenbeck φ p = ε * transportOperator (fun _ => b₀) φ p := by
    intro p
    have h := hcent p
    rw [sub_eq_zero] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have hG : ∫ p, ‖∇ (fun y => φ (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure = 0 := by
    rw [← neg_integral_ornsteinUhlenbeck_mul_self hφ]
    have hfun : (fun p => ornsteinUhlenbeck φ p * φ p) =
        fun p => ε * (transportOperator (fun _ => b₀) φ p * φ p) :=
      funext fun p => by rw [hL p, mul_assoc]
    rw [hfun, integral_const_mul, hT, mul_zero, neg_zero]
  -- Hence `∇_y φ = 0` almost everywhere, and by continuity, positivity of `M` and periodicity
  -- in `x`, everywhere.
  have hGc : Continuous fun p : Vec n × Vec n => ‖∇ (fun y => φ (p.1, y)) p.2‖ ^ 2 :=
    (continuous_gradient_fiber_snd (contDiff_infty.1 hφ.1 1)).norm.pow 2
  have hae : (fun p => ‖∇ (fun y => φ (p.1, y)) p.2‖ ^ 2) =ᵐ[gaussianPhaseMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => by positivity)
      (integrable_norm_gradient_fiber_sq hφ)).1 hG
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at hae
  have hae_x : ∀ᵐ x ∂torusVolume, ∀ y, ‖∇ (fun y' => φ (x, y')) y‖ ^ 2 = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
    rw [gaussianVelocityMeasure, ae_withDensity_iff measurable_ofReal_maxwellian] at hx
    have hx' : ∀ᵐ y, ‖∇ (fun y' => φ (x, y')) y‖ ^ 2 = 0 :=
      hx.mono fun y hy => hy (ENNReal.ofReal_pos.2 (maxwellian_pos y)).ne'
    exact congrFun ((Continuous.ae_eq_iff_eq volume (hGc.comp (Continuous.prodMk_right x))
      continuous_const).1 hx')
  have hae_all : ∀ᵐ x, ∀ y, ‖∇ (fun y' => φ (x, y')) y‖ ^ 2 = 0 :=
    ae_of_ae_torusVolume (P := fun x => ∀ y, ‖∇ (fun y' => φ (x, y')) y‖ ^ 2 = 0)
      (fun z x => by simp only [hφ.2.1 z x]) hae_x
  have hgrad_y : ∀ x y, ∇ (fun y' => φ (x, y')) y = 0 := by
    intro x y
    have h := (Continuous.ae_eq_iff_eq volume (hGc.comp (Continuous.prodMk_left y))
      continuous_const).1 (hae_all.mono fun x hx => hx y)
    simpa using congrFun h x
  -- So `φ(x, y) = a(x)` with `a(x) = φ(x, 0)`.
  have hfib : ∀ x y, φ (x, y) = φ (x, 0) := fun x y =>
    eq_of_forall_gradient_eq_zero (hφd.comp ((differentiable_const x).prodMk differentiable_id))
      (hgrad_y x) y 0
  -- Then `Lφ = 0`, so `𝒯φ = 0`.
  have hLz : ∀ p, ornsteinUhlenbeck φ p = 0 := by
    intro p
    have hc : (fun y => φ (p.1, y)) = fun _ => φ (p.1, 0) := funext fun y => hfib p.1 y
    rw [ornsteinUhlenbeck, hc, InnerProductSpace.laplacian_const, gradient_fun_const,
      inner_zero_right, Pi.zero_apply, sub_zero]
  have hTz : ∀ p, transportOperator (fun _ => b₀) φ p = 0 := fun p => by
    have h := hcent p
    rwa [hLz p, mul_zero, sub_zero] at h
  -- For a constant flow `𝒯φ(x, y) = (b₀ + y)·∇a(x)`, so `∇a = 0` and `a` is constant.
  have hTa : ∀ x y, transportOperator (fun _ => b₀) φ (x, y) =
      ⟪b₀ + y, ∇ (fun x' => φ (x', 0)) x⟫ := by
    intro x y
    have hc : (fun x' => φ (x', y)) = fun x' => φ (x', 0) := funext fun x' => hfib x' y
    rw [transportOperator_eq_compact contDiff_const (contDiff_infty.1 hφ.1 1)]
    simp only [fderiv_fun_const, Pi.zero_apply, map_zero, zero_apply, sub_zero, hc]
  have hga : ∀ x, ∇ (fun x' => φ (x', 0)) x = 0 := by
    intro x
    have h := hTa x (∇ (fun x' => φ (x', 0)) x - b₀)
    rw [hTz, add_sub_cancel, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h.symm)
  have hconst : ∀ x, φ (x, 0) = φ (0, 0) := fun x =>
    eq_of_forall_gradient_eq_zero (hφd.comp (differentiable_id.prodMk (differentiable_const 0)))
      hga x 0
  obtain ⟨x, y⟩ := p
  rw [hfib x y, hconst x]

/-- The local Maxwellian of a constant flow has mass one on `𝕋ⁿ × ℝⁿ`. -/
private theorem integral_localMaxwellian_const (b₀ : Vec n) :
    ∫ p, localMaxwellian (fun _ => b₀) p ∂phaseVolume = 1 := by
  rw [phaseVolume_eq_torusVolume_prod]
  simp only [localMaxwellian]
  rw [integral_fun_snd (fun v : Vec n => maxwellian (v - b₀)),
    integral_sub_right_eq_self (μ := volume) maxwellian b₀, integral_maxwellian]
  simp [Measure.real, volume_unitCube]

/-! ## The constant-flow clause -/

/-- **Constant flows: `ρ_∞^ε = M_b`** (graph node `thm:intro-weighted-L2#constant-b`, its kinetic
half; `main-ndim-projection.tex` l.304–305, proved at l.3739–3740 for `eq:stationary-kfp`,
l.221–226, with the local equilibria of l.268–270). If `b` is constant, then for every `ε > 0`
every normalized smooth solution `ρ` of `eq:stationary-kfp` whose centered profile lies in `𝒮_M`
is the local Maxwellian `M_b`. The source argues by uniqueness of the normalized solution; this
proof uses the energy identity `‖∇_y φ‖²_𝓗 = −ε ⟨𝒯φ, φ⟩_𝓗 = 0`. -/
theorem eq_localMaxwellian_of_isKineticStationaryDensity_of_const {b : Vec n → Vec n}
    (hconst : ∃ b₀, ∀ x, b x = b₀) {ε : ℝ} (hε : 0 < ε) {ρ : Vec n × Vec n → ℝ}
    (hρ : IsKineticStationaryDensity b ε ρ) (hφ : MemSM (centeredProfile b ρ)) :
    ρ = localMaxwellian b := by
  obtain ⟨b₀, hb₀⟩ := hconst
  obtain rfl : b = fun _ => b₀ := funext hb₀
  obtain ⟨hρs, -, hρeq, hmass⟩ := hρ
  have hc := eq_const_of_transportOperator_sub_ornsteinUhlenbeck hε hφ
    (transportOperator_sub_ornsteinUhlenbeck_centeredProfile contDiff_const hρs hρeq)
  -- `ρ = c M_b` with `c = φ(0, 0)`.
  have hρc : ∀ p, ρ p = centeredProfile (fun _ => b₀) ρ (0, 0) *
      localMaxwellian (fun _ => b₀) p := by
    rintro ⟨x, v⟩
    have h := hc (x, v - b₀)
    simp only [centeredProfile] at h
    rw [add_sub_cancel, div_eq_iff (maxwellian_pos _).ne'] at h
    exact h
  -- The mass condition gives `c = 1`.
  have hc1 : centeredProfile (fun _ => b₀) ρ (0, 0) = 1 := by
    rw [integral_congr_ae (ae_of_all _ hρc), integral_const_mul, integral_localMaxwellian_const,
      mul_one] at hmass
    exact hmass
  funext p
  rw [hρc p, hc1, one_mul]

/-- **The constant-flow clause of Theorem `thm:intro-weighted-L2`** (graph node
`thm:intro-weighted-L2#constant-b`; `main-ndim-projection.tex` l.304–305, proved at l.3738–3741).
If `b` is constant, then for every `ε > 0`, every normalized solution `ρ` of `eq:stationary-kfp`
whose centered profile lies in `𝒮_M` and every normalized solution `u` of `eq:stationary-approx`,
`ρ = M_b`, `u ≡ 1`, and the error `ρ − M_b u` vanishes identically. This is the body of the third
conjunct of the frozen Theorem `thm:intro-weighted-L2`. -/
theorem constant_flow_clause {b : Vec n → Vec n} (hconst : ∃ b₀, ∀ x, b x = b₀) {ε : ℝ}
    (hε : 0 < ε) {ρ : Vec n × Vec n → ℝ} {u : Vec n → ℝ}
    (hρ : IsKineticStationaryDensity b ε ρ) (hφ : MemSM (centeredProfile b ρ))
    (hu : IsCorrectedStationaryDensity b ε u) :
    ρ = localMaxwellian b ∧ u = (fun _ => 1) ∧
      (fun p => ρ p - localMaxwellian b p * u p.1) = 0 := by
  have hρM := eq_localMaxwellian_of_isKineticStationaryDensity_of_const hconst hε hρ hφ
  have hu1 := eq_one_of_isCorrectedStationaryDensity_of_const hconst hε hu
  refine ⟨hρM, hu1, ?_⟩
  subst hρM hu1
  funext p
  simp

end StationaryKFP
