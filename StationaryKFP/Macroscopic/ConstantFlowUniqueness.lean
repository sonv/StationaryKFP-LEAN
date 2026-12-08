/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.MeanValue
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.IntegrationByParts
import StationaryKFP.Torus.Lattice

/-!
# Constant flows: the normalized macroscopic stationary density is `1`

The macroscopic half of graph node `thm:intro-weighted-L2#constant-b` of `main-ndim-projection.tex`
(commit `1f1676f`): for constant `b`, `u_∞^ε ≡ 1` (statement l.304–305; proof l.3738–3739, where
`D_x b = 0`, `c = 0` and `F = b`), for the equation `eq:stationary-approx` (l.228–231).

The source identifies `u_∞^ε` with `1` by uniqueness of the normalized solution
(graph node `sec:intro.stationary-densities#approx-unique`). This module uses an energy identity
instead, and so proves the conclusion for every normalized smooth periodic solution and every
`ε > 0`. For constant `b ≡ b₀`, `c = (D_x b) b = 0` and `F = b₀`, so `eq:stationary-approx` reads
`b₀·∇u = εΔu`. Multiplying by `u` and integrating over `𝕋ⁿ`,
`∫ u b₀·∇u = ½ ∫ ∂_{b₀}(u²) = 0` and `∫ (|∇u|² + uΔu) = ∑ⱼ ∫ ∂ⱼ(u ∂ⱼu) = 0`, both by the
boundary-free integration by parts on `𝕋ⁿ`. Hence `ε ∫ |∇u|² = 0`. A continuous periodic function
that vanishes almost everywhere on `𝕋ⁿ` vanishes everywhere, so `∇u ≡ 0`, `u` is constant, and the
mass condition `∫ u = 1` with `|𝕋ⁿ| = 1` gives `u ≡ 1`.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- A continuous function is integrable on `𝕋ⁿ`: the unit cube lies in the compact `[0,1]ⁿ`. -/
private theorem integrable_torus_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume := by
  have hK : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine (hg.continuousOn.integrableOn_compact hK).mono_set fun x hx => ?_
  exact ⟨WithLp.ofLp x, mem_univ_pi.2 fun i => Ioo_subset_Icc_self (hx i), WithLp.toLp_ofLp _ _⟩

/-- A constant vector field is divergence free. -/
private theorem divergence_const (c x : Vec n) : divergence (fun _ => c) x = 0 := by
  simp [divergence]

/-- A differentiable function whose gradient vanishes everywhere is constant. -/
private theorem eq_of_gradient_eq_zero {w : Vec n → ℝ} (hw : Differentiable ℝ w)
    (h : ∀ x, ∇ w x = 0) (x y : Vec n) : w x = w y := by
  refine is_const_of_fderiv_eq_zero hw (fun z => ?_) x y
  ext v
  rw [← inner_gradient_left, h z, inner_zero_left, zero_apply]

/-- **The macroscopic energy identity for a constant flow.** For `b ≡ b₀`, a smooth periodic
solution of `eq:stationary-approx` has `∫_{𝕋ⁿ} |∇u|² = 0`. -/
private theorem integral_norm_gradient_sq_eq_zero {b₀ : Vec n} {ε : ℝ} (hε : 0 < ε)
    {u : Vec n → ℝ} (hs : ContDiff ℝ ∞ u) (hper : IsPeriodic u)
    (heq : ∀ x, stationaryCorrectedOperator (fun _ => b₀) ε u x = 0) :
    ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume = 0 := by
  have hd : Differentiable ℝ u := hs.differentiable (by simp)
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hs).2
  have hDd : Differentiable ℝ (fderiv ℝ u) := hDu.differentiable (by simp)
  -- The equation `b₀·∇u = εΔu`: `c = 0` and `F = b₀`.
  have hpt : ∀ x, ⟪b₀, ∇ u x⟫ = ε * Δ u x := by
    intro x
    have hF : correctedDrift (fun _ : Vec n => b₀) ε = fun _ => b₀ := by
      funext y
      simp [correctedDrift, acceleration]
    have h := heq x
    rw [stationaryCorrectedOperator, hF, divergence_smul (hd x) (differentiableAt_const b₀),
      divergence_const, mul_zero, add_zero, sub_eq_zero] at h
    exact h
  -- The two periodic `C¹` functions `u²` and `u ∂ⱼu`.
  set e : Fin n → Vec n := fun j => EuclideanSpace.single j 1 with he
  have hsq : ContDiff ℝ 1 fun y => u y * u y := contDiff_infty.1 (hs.mul hs) 1
  have hsq_per : IsPeriodic fun y => u y * u y := fun z x => by simp only [hper z x]
  have hprod : ∀ j, ContDiff ℝ 1 fun y => u y * fderiv ℝ u y (e j) := fun j =>
    contDiff_infty.1 (hs.mul (hDu.clm_apply contDiff_const)) 1
  have hprod_per : ∀ j, IsPeriodic fun y => u y * fderiv ℝ u y (e j) := fun j z x => by
    simp only [hper z x, isPeriodic_fderiv hper z x]
  -- Their derivatives: `∂_{b₀}(u²) = 2u b₀·∇u` and `∑ⱼ ∂ⱼ(u ∂ⱼu) = |∇u|² + uΔu`.
  set A : Vec n → ℝ := fun x => fderiv ℝ (fun y => u y * u y) x b₀ with hA
  set D : Fin n → Vec n → ℝ := fun j x => fderiv ℝ (fun y => u y * fderiv ℝ u y (e j)) x (e j)
    with hD
  have hA_eq : ∀ x, A x = 2 * ε * (u x * Δ u x) := by
    intro x
    have h := ((hd x).hasFDerivAt.fun_mul (hd x).hasFDerivAt).fderiv
    simp only [hA]
    rw [h, add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left, real_inner_comm, hpt x]
    ring
  have hD_eq : ∀ x, ∑ j, D j x = ‖∇ u x‖ ^ 2 + u x * Δ u x := by
    intro x
    have h : ∀ j, D j x = fderiv ℝ u x (e j) ^ 2 + u x * fderiv ℝ (fderiv ℝ u) x (e j) (e j) := by
      intro j
      have hj := ((hd x).hasFDerivAt.fun_mul (hasFDerivAt_fderiv_apply (hDd x) (e j))).fderiv
      simp only [hD]
      rw [hj, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ContinuousLinearMap.flip_apply]
      ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← laplacian_eq_sum, ← real_inner_self_eq_norm_sq, inner_eq_sum]
    simp only [gradient_apply, he, sq]
  -- The pointwise identity `|∇u|² = ∑ⱼ ∂ⱼ(u ∂ⱼu) − (2ε)⁻¹ ∂_{b₀}(u²)`.
  have hE : ∀ x, ‖∇ u x‖ ^ 2 = ∑ j, D j x - (2 * ε)⁻¹ * A x := by
    intro x
    rw [hD_eq, hA_eq]
    field_simp
    ring
  -- Integration over `𝕋ⁿ`.
  have hA_int : Integrable A torusVolume :=
    integrable_torus_of_continuous ((hsq.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)
  have hD_int : ∀ j, Integrable (D j) torusVolume := fun j =>
    integrable_torus_of_continuous (((hprod j).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)
  have hA0 : ∫ x, A x ∂torusVolume = 0 := integral_fderiv_eq_zero_of_isPeriodic hsq hsq_per b₀
  have hD0 : ∀ j, ∫ x, D j x ∂torusVolume = 0 := fun j =>
    integral_fderiv_eq_zero_of_isPeriodic (hprod j) (hprod_per j) (e j)
  rw [integral_congr_ae (ae_of_all _ hE),
    integral_sub (integrable_finsetSum _ fun j _ => hD_int j) (hA_int.const_mul _),
    integral_finsetSum _ fun j _ => hD_int j, integral_const_mul, hA0]
  simp only [hD0, Finset.sum_const_zero, mul_zero, sub_zero]

/-- **Constant flows: `u_∞^ε ≡ 1`** (graph node `thm:intro-weighted-L2#constant-b`, its
macroscopic half; `main-ndim-projection.tex` l.304–305, proved at l.3738–3739 for
`eq:stationary-approx`, l.228–231). If `b` is constant, then for every `ε > 0` every normalized
smooth periodic solution of `eq:stationary-approx` is `u ≡ 1`. The source argues by uniqueness of
the normalized solution; this proof uses the energy identity `ε ∫_{𝕋ⁿ} |∇u|² = 0`. -/
theorem eq_one_of_isCorrectedStationaryDensity_of_const {b : Vec n → Vec n}
    (hconst : ∃ b₀, ∀ x, b x = b₀) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) : u = fun _ => 1 := by
  obtain ⟨b₀, hb₀⟩ := hconst
  obtain rfl : b = fun _ => b₀ := funext hb₀
  obtain ⟨hs, hper, heq, hmass⟩ := hu
  have hd : Differentiable ℝ u := hs.differentiable (by simp)
  have hgc : Continuous fun x => ‖∇ u x‖ ^ 2 :=
    (continuous_gradient (contDiff_infty.1 hs 1)).norm.pow 2
  -- `|∇u|²` vanishes almost everywhere on `𝕋ⁿ`, hence everywhere.
  have hae : (fun x => ‖∇ u x‖ ^ 2) =ᵐ[torusVolume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => by positivity)
      (integrable_torus_of_continuous hgc)).1 (integral_norm_gradient_sq_eq_zero hε hs hper heq)
  have hae' : ∀ᵐ x, ‖∇ u x‖ ^ 2 = 0 :=
    ae_of_ae_torusVolume (P := fun x => ‖∇ u x‖ ^ 2 = 0)
      (fun z x => by rw [isPeriodic_gradient hper z x]) hae
  have hzero : (fun x => ‖∇ u x‖ ^ 2) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hgc continuous_const).1 hae'
  have hgrad : ∀ x, ∇ u x = 0 := fun x => by
    simpa using congrFun hzero x
  -- `u` is constant, and its mass is one.
  have hconst_u : ∀ x, u x = u 0 := fun x => eq_of_gradient_eq_zero hd hgrad x 0
  have hu0 : u 0 = 1 := by
    rw [integral_congr_ae (ae_of_all _ hconst_u), integral_const] at hmass
    simpa [Measure.real, volume_unitCube] using hmass
  funext x
  rw [hconst_u x, hu0]

end StationaryKFP
