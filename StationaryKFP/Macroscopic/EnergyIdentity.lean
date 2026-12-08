/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The energy identity at fixed `ε`

Graph node `thm:selected-stationary-limit#energy-identity-eps` of `main-ndim-projection.tex`
(commit `1f1676f`, step 5 of the proof of `thm:selected-stationary-limit`,
`eq:limit-energy-identity`, l.4049–4062). Testing `eq:stationary-u` with
`u_ε`, the transport term cancels, `⟨b·∇ₓu_ε, u_ε⟩ = ½ ∫ b·∇ₓ(u_ε²) dx = 0`; dividing by `ε` and
integrating the `c` term by parts gives
`‖∇ₓu_ε‖²_{L²} = −∫ c u_ε·∇ₓu_ε dx = ½ ∫ κ_b u_ε² dx`, where `c = (D_x b) b` and `κ_b = ∇ₓ·c`.
For smooth periodic divergence-free `b`, this module proves:
* `integral_inner_gradient_mul_self`: `∫ (b·∇ₓw) w = ½ ∫ b·∇ₓ(w²) = 0` for every smooth periodic
  `w`, not only for the solution;
* `weakTransport_self_eq_zero`: the same cancellation for the pairing `⟨b·∇ₓw, w⟩` of
  `eq:weak-operators`;
* `IsCorrectedStationaryDensity.integral_norm_gradient_sq_eq`: the identity
  `eq:limit-energy-identity` for a normalized smooth solution `u` of `eq:stationary-approx`
  (l.228–231), at every fixed `ε ≠ 0`.

All integrations by parts are classical, on the torus and without boundary terms: for smooth
periodic `φ` and `F`, `∇ₓ·(φ F) = F·∇ₓφ + φ ∇ₓ·F` has integral zero
(`integral_fderiv_eq_zero_of_isPeriodic`, applied to the coordinates of `φ F`), and
`∇ₓ(w²) = 2 w ∇ₓw`. The solution satisfies `b·∇ₓu = ε ∇ₓ·(∇ₓu + c u)` pointwise
(`inner_gradient_eq_mul_divergence`); multiplied by `u` and integrated, this gives
`ε ∫ (∇ₓu + c u)·∇ₓu = 0`. The integrals exist because every function involved is continuous and
periodic and the cell has volume `1` (`memLp_torus_of_continuous`).

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`); positivity is not used. Nothing here assumes the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the existence or
uniqueness of the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Integration by parts on the torus -/

/-- A continuous function is integrable on `𝕋ⁿ`. -/
private theorem integrable_torus_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume :=
  (memLp_torus_of_continuous hg).integrable one_le_two

/-- The divergence of a `C¹` vector field is continuous. -/
private theorem continuous_divergence_of_contDiff {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  have h : ∀ i, Continuous fun x => fderiv ℝ F x (EuclideanSpace.single i 1) := fun i =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp (h i)

/-- `∫_{𝕋ⁿ} ∇·F dx = 0` for a `C¹` periodic vector field `F`. -/
private theorem integral_divergence_eq_zero {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F)
    (hF_per : IsPeriodic F) : ∫ x, divergence F x ∂torusVolume = 0 := by
  have hFi : ∀ i, ContDiff ℝ 1 fun y => F y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hF
  have hFi_per : ∀ i, IsPeriodic fun y => F y i := fun i z y => by
    simp only [hF_per z y]
  have hcoord : ∀ x i, fderiv ℝ F x (EuclideanSpace.single i 1) i =
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) := fun x i => by
    rw [(hasFDerivAt_coord ((hF.differentiable one_ne_zero) x).hasFDerivAt i).fderiv]
    simp
  have hcont : ∀ i, Continuous fun x =>
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) := fun i =>
    ((hFi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [divergence, hcoord]
  rw [integral_finsetSum _ fun i _ => integrable_torus_of_continuous (hcont i)]
  exact Finset.sum_eq_zero fun i _ =>
    integral_fderiv_eq_zero_of_isPeriodic (hFi i) (hFi_per i) _

/-- **Integration by parts on `𝕋ⁿ`**: `∫ F·∇φ dx = −∫ φ ∇·F dx` for smooth periodic `φ` and `F`,
since `∇·(φ F) = F·∇φ + φ ∇·F` has integral zero. -/
private theorem integral_inner_gradient_eq_neg {φ : Vec n → ℝ} {F : Vec n → Vec n}
    (hφ : ContDiff ℝ ∞ φ) (hφ_per : IsPeriodic φ) (hF : ContDiff ℝ ∞ F)
    (hF_per : IsPeriodic F) :
    ∫ x, ⟪F x, ∇ φ x⟫ ∂torusVolume = -∫ x, φ x * divergence F x ∂torusVolume := by
  have hper : IsPeriodic fun y => φ y • F y := fun z y => by
    simp only [hφ_per z y, hF_per z y]
  have h0 : ∫ x, divergence (fun y => φ y • F y) x ∂torusVolume = 0 :=
    integral_divergence_eq_zero ((hφ.smul hF).of_le (by simp)) hper
  have hpt : ∀ x, divergence (fun y => φ y • F y) x = ⟪F x, ∇ φ x⟫ + φ x * divergence F x :=
    fun x => divergence_smul (hφ.differentiable (by simp) x) (hF.differentiable (by simp) x)
  simp only [hpt] at h0
  rw [integral_add (integrable_torus_of_continuous
      (hF.continuous.inner (continuous_gradient (hφ.of_le (by simp)))))
    (integrable_torus_of_continuous
      (hφ.continuous.fun_mul (continuous_divergence_of_contDiff (hF.of_le (by simp)))))] at h0
  linarith

/-- `v·∇(w²) = 2 w v·∇w` for differentiable `w`. -/
private theorem inner_gradient_sq {w : Vec n → ℝ} (hw : Differentiable ℝ w) (v x : Vec n) :
    ⟪v, ∇ (fun x' => w x' ^ 2) x⟫ = 2 * (w x * ⟪v, ∇ w x⟫) := by
  rw [real_inner_comm, inner_gradient_left, real_inner_comm, inner_gradient_left,
    ((hw x).hasFDerivAt.pow 2).fderiv]
  norm_num
  ring

/-! ### The transport term -/

/-- **The transport term cancels** (graph node `thm:selected-stationary-limit#energy-identity-eps`,
step 5 of the proof of `thm:selected-stationary-limit`, `main-ndim-projection.tex` l.4050–4054):
for smooth periodic `b` with `∇ₓ·b = 0` and every smooth periodic `w`,
`∫_{𝕋ⁿ} (b·∇ₓ w) w dx = ½ ∫_{𝕋ⁿ} b·∇ₓ(w²) dx` and `∫_{𝕋ⁿ} b·∇ₓ(w²) dx = 0`. -/
theorem integral_inner_gradient_mul_self {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {w : Vec n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsPeriodic w) :
    ∫ x, ⟪b x, ∇ w x⟫ * w x ∂torusVolume =
        (1 / 2) * ∫ x, ⟪b x, ∇ (fun x' => w x' ^ 2) x⟫ ∂torusVolume ∧
      ∫ x, ⟪b x, ∇ (fun x' => w x' ^ 2) x⟫ ∂torusVolume = 0 := by
  have hsq : ∀ x, ⟪b x, ∇ (fun x' => w x' ^ 2) x⟫ = 2 * (⟪b x, ∇ w x⟫ * w x) := fun x => by
    rw [inner_gradient_sq (hw.differentiable (by simp)), mul_comm (w x)]
  refine ⟨?_, ?_⟩
  · simp only [hsq, integral_const_mul]
    ring
  · rw [integral_inner_gradient_eq_neg (hw.pow 2) (fun z x => by simp only [hw_per z x]) hb
      hb_per]
    simp [hb_div]

/-- **The transport pairing vanishes** (graph node
`thm:selected-stationary-limit#energy-identity-eps`, `main-ndim-projection.tex` l.4050–4054):
for smooth periodic `b` with `∇ₓ·b = 0` and every smooth periodic `w`, the pairing
`⟨b·∇ₓ w, w⟩ = −∫_{𝕋ⁿ} w b·∇ₓ w dx` of `eq:weak-operators` is zero. -/
theorem weakTransport_self_eq_zero {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {w : Vec n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsPeriodic w) :
    weakTransport b w w (∇ w) = 0 := by
  obtain ⟨h1, h2⟩ := integral_inner_gradient_mul_self hb hb_per hb_div hw hw_per
  rw [h2, mul_zero] at h1
  show -∫ x, w x * ⟪b x, ∇ w x⟫ ∂torusVolume = 0
  rw [neg_eq_zero]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)).trans h1

/-! ### The energy identity -/

/-- **The energy identity** `eq:limit-energy-identity` (graph node
`thm:selected-stationary-limit#energy-identity-eps`, `main-ndim-projection.tex` l.4049–4062) at
fixed `ε ≠ 0`: for smooth periodic `b` with `∇ₓ·b = 0`, a normalized smooth solution `u` of
`eq:stationary-approx` satisfies `‖∇ₓ u‖²_{L²} = −∫_{𝕋ⁿ} u c·∇ₓ u dx = ½ ∫_{𝕋ⁿ} κ_b u² dx`,
where `c = (D_x b) b` and `κ_b = ∇ₓ·c`. -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_sq_eq {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ}
    (hε : ε ≠ 0) {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) :
    ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume = -∫ x, u x * ⟪acceleration b x, ∇ u x⟫ ∂torusVolume ∧
      -∫ x, u x * ⟪acceleration b x, ∇ u x⟫ ∂torusVolume =
        (1 / 2) * ∫ x, divergence (acceleration b) x * u x ^ 2 ∂torusVolume := by
  have hus : ContDiff ℝ ∞ u := hu.1
  have hup : IsPeriodic u := hu.2.1
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hc_per : IsPeriodic (acceleration b) := hb_per.isPeriodic_acceleration
  have hgu : Continuous (∇ u) := continuous_gradient (hus.of_le (by simp))
  have hV : ContDiff ℝ ∞ fun x' => ∇ u x' + u x' • acceleration b x' :=
    (contDiff_gradient hus).add (hus.smul hc)
  have hV_per : IsPeriodic fun x' => ∇ u x' + u x' • acceleration b x' := fun z x => by
    simp only [isPeriodic_gradient hup z x, hup z x, hc_per z x]
  -- the transport term vanishes: `∫ u b·∇u = 0`
  have hT : ∫ x, u x * ⟪b x, ∇ u x⟫ ∂torusVolume = 0 :=
    neg_eq_zero.1 (weakTransport_self_eq_zero hb hb_per hb_div hus hup)
  -- testing `b·∇u = ε ∇·(∇u + c u)` with `u` and dividing by `ε`: `∫ u ∇·(∇u + c u) = 0`
  have hdiv : ∫ x, u x * divergence (fun x' => ∇ u x' + u x' • acceleration b x') x
      ∂torusVolume = 0 := by
    have h : ε * ∫ x, u x * divergence (fun x' => ∇ u x' + u x' • acceleration b x') x
        ∂torusVolume = 0 := by
      rw [← integral_const_mul]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans hT
      rw [inner_gradient_eq_mul_divergence hb hb_div hu x]
      ring
    exact (mul_eq_zero.1 h).resolve_left hε
  -- integrating by parts: `∫ (∇u + c u)·∇u = −∫ u ∇·(∇u + c u) = 0`
  have hIBP := integral_inner_gradient_eq_neg hus hup hV hV_per
  rw [hdiv, neg_zero] at hIBP
  have hpt : ∀ x, ⟪∇ u x + u x • acceleration b x, ∇ u x⟫ =
      ‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [hpt] at hIBP
  rw [integral_add (integrable_torus_of_continuous (hgu.norm.fun_pow 2))
    (integrable_torus_of_continuous (hus.continuous.fun_mul (hc.continuous.inner hgu)))] at hIBP
  -- the `c` term: `2 ∫ u c·∇u = ∫ c·∇(u²) = −∫ (∇·c) u²`
  have hIBP2 := integral_inner_gradient_eq_neg (hus.pow 2) (fun z x => by simp only [hup z x])
    hc hc_per
  simp only [inner_gradient_sq (hus.differentiable (by simp)), integral_const_mul] at hIBP2
  have hcomm : ∫ x, divergence (acceleration b) x * u x ^ 2 ∂torusVolume =
      ∫ x, u x ^ 2 * divergence (acceleration b) x ∂torusVolume :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  refine ⟨by linarith, ?_⟩
  rw [hcomm]
  linarith

end StationaryKFP
