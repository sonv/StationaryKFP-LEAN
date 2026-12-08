/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A function in `H¹(𝕋ⁿ)` with zero weak gradient is constant

This is one of the modules that prove external inputs of the graph, which the source uses
without proof. It proves the second use
of the graph node `ext:poincare-torus` in `main-ndim-projection.tex` (commit `1f1676f`), at
l.3929–3930: "Since the torus is connected, the Poincaré inequality implies that `T_k(θ)` is
constant". The statement is for a general `w ∈ H¹(𝕋ⁿ)`: if the weak gradient `Dw` of `w` vanishes
almost everywhere on the cell, then `w` is almost everywhere equal to a constant
(`IsPeriodicH1With.exists_ae_eq_const`).

The proof is by mollification, and needs no Poincaré inequality.
* `Dw` is periodic and vanishes almost everywhere on the cell, so it vanishes almost everywhere on
  `ℝⁿ` (`ae_of_ae_torusVolume`); hence `∫ w ∇φ = 0` for every smooth compactly supported `φ`.
* For a normed smooth bump `ρ`, the derivative of the convolution `w ⋆ ρ = ρ ⋆ w` at `x` tests
  `w` against the derivatives of the test function `s ↦ ρ (x − s)`
  (`HasCompactSupport.hasFDerivAt_convolution_right`), so it vanishes, and `ρ ⋆ w` is a constant
  `c_ρ` (`is_const_of_fderiv_eq_zero`).
* For the bumps `ρ_k` of radii `1/(k+1)` and `2/(k+1)`, `ρ_k ⋆ w → w` almost everywhere
  (`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`, with
  `IsPeriodicH1With.locallyIntegrable`). So the constants `c_{ρ_k}` converge to `w x₀` for some
  `x₀`, and to `w x` for almost every `x`; hence `w = w x₀` almost everywhere.

The argument covers `n = 0`, where `volume` is a point mass.
-/

public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Testing against directional derivatives -/

/-- If `∫ w ∇φ = 0` for every smooth compactly supported `φ`, then `∫ w ∂ᵥφ = 0` for every such
`φ` and every direction `v`. -/
private theorem integral_mul_fderiv_eq_zero {w : Vec n → ℝ} (hw : LocallyIntegrable w)
    (h0 : ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, w x • ∇ φ x = 0)
    {φ : Vec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : Vec n) :
    ∫ x, w x * fderiv ℝ φ x v = 0 := by
  have hint : Integrable fun x => w x • ∇ φ x :=
    hw.integrable_smul_right_of_hasCompactSupport (continuous_gradient (hφ.of_le (by simp)))
      ((hφc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _))
  calc ∫ x, w x * fderiv ℝ φ x v = ∫ x, ⟪v, w x • ∇ φ x⟫ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [inner_smul_right]
    _ = 0 := by rw [integral_inner hint v, h0 φ hφ hφc, inner_zero_right]

/-! ### Mollifications are constant -/

/-- Convolution of real functions is commutative. -/
private theorem convolution_lsmul_comm (f g : Vec n → ℝ) (x : Vec n) :
    (f ⋆[lsmul ℝ ℝ, volume] g) x = (g ⋆[lsmul ℝ ℝ, volume] f) x := by
  rw [convolution_lsmul_swap, convolution_lsmul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  exact mul_comm _ _

/-- If `∫ w ∇φ = 0` for every smooth compactly supported `φ`, then the convolution of `w` with a
normed smooth bump is constant. -/
private theorem convolution_normed_bump_eq {w : Vec n → ℝ} (hw : LocallyIntegrable w)
    (h0 : ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, w x • ∇ φ x = 0)
    (ψ : ContDiffBump (0 : Vec n)) (x y : Vec n) :
    (w ⋆[lsmul ℝ ℝ, volume] ψ.normed volume) x = (w ⋆[lsmul ℝ ℝ, volume] ψ.normed volume) y := by
  have hψc : HasCompactSupport (ψ.normed volume) := ψ.hasCompactSupport_normed
  have hψ : ContDiff ℝ ∞ (ψ.normed volume) := ψ.contDiff_normed
  have hψ1 : ContDiff ℝ 1 (ψ.normed volume) := hψ.of_le (by simp)
  have hderiv : ∀ x, HasFDerivAt (w ⋆[lsmul ℝ ℝ, volume] ψ.normed volume)
      (0 : Vec n →L[ℝ] ℝ) x := by
    intro x
    have h := hψc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hw hψ1 x
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [convolution_precompR_apply (lsmul ℝ ℝ) hw (hψc.fderiv ℝ)
      (hψ1.continuous_fderiv one_ne_zero) x v, convolution_lsmul]
    set φ : Vec n → ℝ := fun t => ψ.normed volume (x - t)
    have hφ : ContDiff ℝ ∞ φ := hψ.comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ := hψc.comp_homeomorph (Homeomorph.subLeft x)
    have hφd : ∀ t, fderiv ℝ φ t v = -fderiv ℝ (ψ.normed volume) (x - t) v := by
      intro t
      have hd : HasFDerivAt φ
          ((fderiv ℝ (ψ.normed volume) (x - t)).comp (-ContinuousLinearMap.id ℝ (Vec n))) t :=
        (hψ1.differentiable one_ne_zero (x - t)).hasFDerivAt.comp t
          ((hasFDerivAt_id t).const_sub x)
      rw [hd.fderiv]
      simp
    have h1 := integral_mul_fderiv_eq_zero hw h0 hφ hφc v
    simp only [hφd, mul_neg, integral_neg, neg_eq_zero] at h1
    simp only [smul_eq_mul, zero_apply]
    exact h1.symm
  exact is_const_of_fderiv_eq_zero (fun x => (hderiv x).differentiableAt)
    (fun x => (hderiv x).fderiv) x y

/-! ### A sequence of shrinking bumps -/

/-- The smooth bump of radii `1/(k+1)` and `2/(k+1)` around `0`. -/
private noncomputable def shrinkingBump (k : ℕ) : ContDiffBump (0 : Vec n) where
  rIn := 1 / (k + 1)
  rOut := 2 / (k + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two (by positivity)

/-- The outer radii `2/(k+1)` of the shrinking bumps tend to `0`. -/
private theorem tendsto_shrinkingBump_rOut :
    Tendsto (fun k => (shrinkingBump (n := n) k).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h
  exact h.congr fun k => mul_one_div 2 ((k : ℝ) + 1)

/-- The outer radius of each shrinking bump is at most (in fact exactly) twice its inner radius. -/
private theorem shrinkingBump_rOut_le (k : ℕ) :
    (shrinkingBump (n := n) k).rOut ≤ 2 * (shrinkingBump (n := n) k).rIn :=
  (mul_one_div 2 ((k : ℝ) + 1)).ge

/-! ### Zero weak gradient -/

/-- **An `H¹(𝕋ⁿ)` function with zero weak gradient is a.e. constant** (l.3929–3930, the second
use of `ext:poincare-torus`): if `IsPeriodicH1With w Dw` and `Dw = 0` a.e. on the cell, then `w`
is a.e. equal on `ℝⁿ` to a constant. -/
theorem IsPeriodicH1With.exists_ae_eq_const {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (hD : ∀ᵐ x ∂torusVolume, Dw x = 0) :
    ∃ c : ℝ, w =ᵐ[volume] fun _ => c := by
  have hwl : LocallyIntegrable w := hw.locallyIntegrable
  have hD' : ∀ᵐ x, Dw x = 0 :=
    ae_of_ae_torusVolume (P := fun x => Dw x = 0) (fun z x => by rw [hw.2.1 z x]) hD
  have h0 : ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, w x • ∇ φ x = 0 := by
    intro φ hφ hφc
    rw [hw.2.2.2.2 φ hφ hφc, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hD'] with x hx
    simp only [hx, smul_zero, Pi.zero_apply]
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    tendsto_shrinkingBump_rOut (Eventually.of_forall shrinkingBump_rOut_le) hwl
  have hc : ∀ k x, ((shrinkingBump k).normed volume ⋆[lsmul ℝ ℝ, volume] w) x =
      ((shrinkingBump k).normed volume ⋆[lsmul ℝ ℝ, volume] w) 0 := by
    intro k x
    rw [convolution_lsmul_comm, convolution_lsmul_comm _ w]
    exact convolution_normed_bump_eq hwl h0 _ x 0
  have : (ae (volume : Measure (Vec n))).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨x₀, hx₀⟩ := hconv.exists
  refine ⟨w x₀, ?_⟩
  filter_upwards [hconv] with x hx
  simp only [hc _ x] at hx
  simp only [hc _ x₀] at hx₀
  exact tendsto_nhds_unique hx hx₀

end StationaryKFP
