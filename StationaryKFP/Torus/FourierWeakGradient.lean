/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
import StationaryKFP.Torus.WeakIntegrationByParts
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.H1
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Fourier coefficients of a weak gradient

Infrastructure, no graph node (source `main-ndim-projection.tex` at commit `1f1676f`). For
`w ∈ H¹(𝕋ⁿ)` with weak gradient `Dw`, every coordinate `i` and every `k ∈ ℤⁿ`,
`(Dᵢw)^(k) = 2πi kᵢ ŵ(k)` (`IsPeriodicH1With.torusFourierCoeff_weakGradient`), the `H¹` form of
`torusFourierCoeff_fderiv_single` (`StationaryKFP.Torus.FourierCoefficients`).

This is infrastructure for ruling R6's route "smooth functions first, then one density lemma": it
identifies the gradients of the box truncations of `StationaryKFP.Torus.H1Density`, the
approximation the source invokes at l.2068–2069. Nothing uses a mollifier library or outside code.

The proof tests the weak gradient on the cell (`integral_inner_mul_weakGradient`) against the
smooth periodic fields `h eᵢ`, with `h` the real and the imaginary part of `e_{−k}`, which gives
`∫_{𝕋ⁿ} h Dᵢw = −∫_{𝕋ⁿ} (∂ᵢh) w`, and recombines the two parts with
`∂ᵢ e_{−k} = −2πi kᵢ e_{−k}`.
-/

public section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- `∫_{𝕋ⁿ} h ∂ᵢw = −∫_{𝕋ⁿ} (∂ᵢh) w` for a smooth periodic real `h` and `w ∈ H¹(𝕋ⁿ)`. -/
private theorem integral_mul_weakGradient_apply {h : Vec n → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh_per : IsPeriodic h) {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (i : Fin n) :
    ∫ x, h x * Dw x i ∂torusVolume =
      -∫ x, fderiv ℝ h x (EuclideanSpace.single i 1) * w x ∂torusVolume := by
  have hψ : ContDiff ℝ ∞ fun x => h x • EuclideanSpace.single i (1 : ℝ) :=
    hh.smul contDiff_const
  have hψ_per : IsPeriodic fun x => h x • EuclideanSpace.single i (1 : ℝ) := fun z x => by
    simp only [hh_per z x]
  have key := integral_inner_mul_weakGradient hψ hψ_per hw
  have hin : ∀ x, ⟪h x • EuclideanSpace.single i (1 : ℝ), Dw x⟫ = h x * Dw x i := fun x => by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hdiv : ∀ x, divergence (fun x => h x • EuclideanSpace.single i (1 : ℝ)) x =
      fderiv ℝ h x (EuclideanSpace.single i 1) := fun x => by
    rw [divergence_smul ((hh.differentiable (by simp)) x) (differentiableAt_const _),
      EuclideanSpace.inner_single_left, gradient_apply]
    simp [divergence]
  simp only [hin, hdiv] at key
  exact key

/-- The derivative of the real part of a differentiable complex function. -/
private theorem fderiv_re_apply {g : Vec n → ℂ} {x : Vec n} (hg : DifferentiableAt ℝ g x)
    (v : Vec n) : fderiv ℝ (fun y => (g y).re) x v = (fderiv ℝ g x v).re := by
  have h : HasFDerivAt (fun y => Complex.reCLM (g y)) (Complex.reCLM.comp (fderiv ℝ g x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt
  simpa using congrArg (fun L => L v) h.fderiv

/-- The derivative of the imaginary part of a differentiable complex function. -/
private theorem fderiv_im_apply {g : Vec n → ℂ} {x : Vec n} (hg : DifferentiableAt ℝ g x)
    (v : Vec n) : fderiv ℝ (fun y => (g y).im) x v = (fderiv ℝ g x v).im := by
  have h : HasFDerivAt (fun y => Complex.imCLM (g y)) (Complex.imCLM.comp (fderiv ℝ g x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hg.hasFDerivAt
  simpa using congrArg (fun L => L v) h.fderiv

/-- `∫_{𝕋ⁿ} g ∂ᵢw = −∫_{𝕋ⁿ} (∂ᵢg) w` for a smooth periodic complex `g` and `w ∈ H¹(𝕋ⁿ)`. -/
private theorem integral_mul_weakGradient_apply_complex {g : Vec n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hg_per : IsPeriodic g) {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (i : Fin n) :
    ∫ x, g x * (Dw x i : ℂ) ∂torusVolume =
      -∫ x, fderiv ℝ g x (EuclideanSpace.single i 1) * (w x : ℂ) ∂torusVolume := by
  have hd : ∀ x, DifferentiableAt ℝ g x := fun x => (hg.differentiable (by simp)) x
  have hDwi : MemLp (fun x => (Dw x i : ℂ)) 2 torusVolume :=
    (hw.2.2.2.1.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).ofReal
  have hwL : MemLp (fun x => (w x : ℂ)) 2 torusVolume := hw.2.2.1.ofReal
  have hdg : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single i 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : Integrable (fun x => g x * (Dw x i : ℂ)) torusVolume :=
    (memLp_torus_of_continuous hg.continuous).integrable_mul hDwi
  have hint2 : Integrable (fun x => fderiv ℝ g x (EuclideanSpace.single i 1) * (w x : ℂ))
      torusVolume :=
    (memLp_torus_of_continuous hdg).integrable_mul hwL
  have hre := integral_mul_weakGradient_apply (h := fun x => (g x).re)
    (Complex.reCLM.contDiff.comp hg) (fun z x => by simp only [hg_per z x]) hw i
  have him := integral_mul_weakGradient_apply (h := fun x => (g x).im)
    (Complex.imCLM.contDiff.comp hg) (fun z x => by simp only [hg_per z x]) hw i
  simp only [fderiv_re_apply (hd _), fderiv_im_apply (hd _)] at hre him
  have e1 := integral_re hint1
  have e2 := integral_re hint2
  have e3 := integral_im hint1
  have e4 := integral_im hint2
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at e1 e2 e3 e4
  apply Complex.ext
  · rw [Complex.neg_re, ← e1, ← e2]
    simpa using hre
  · rw [Complex.neg_im, ← e3, ← e4]
    simpa using him

/-- **The coefficient identity for `H¹(𝕋ⁿ)`** (infrastructure, no graph node): for an `H¹` pair
`(w, Dw)`, every `i` and every `k ∈ ℤⁿ`, `(Dᵢw)^(k) = 2πi kᵢ ŵ(k)`. It is the `H¹` form of
`torusFourierCoeff_fderiv_single`. Route: `integral_inner_mul_weakGradient`
(`Torus/WeakIntegrationByParts`) with the smooth periodic fields `ψ = cos(2π⟨k, ·⟩) eᵢ` and
`ψ = sin(2π⟨k, ·⟩) eᵢ`, whose divergences are `−2πkᵢ sin(2π⟨k, ·⟩)` and `2πkᵢ cos(2π⟨k, ·⟩)`,
gives `∫ cos·Dᵢw = 2πkᵢ ∫ sin·w` and `∫ sin·Dᵢw = −2πkᵢ ∫ cos·w`; then
`e_{−k} = cos − i sin`. All integrands are integrable on the cell (`w, Dw ∈ L²`, the cell has
mass one). -/
theorem IsPeriodicH1With.torusFourierCoeff_weakGradient {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (i : Fin n) (k : Fin n → ℤ) :
    torusFourierCoeff (fun x => (Dw x i : ℂ)) k =
      2 * Real.pi * Complex.I * (k i : ℂ) * torusFourierCoeff (fun x => (w x : ℂ)) k := by
  have h := integral_mul_weakGradient_apply_complex (contDiff_torusFourier (-k))
    (isPeriodic_torusFourier (-k)) hw i
  have hin : ⟪latticeVec (-k), EuclideanSpace.single i (1 : ℝ)⟫ = -(k i : ℝ) := by
    rw [EuclideanSpace.inner_single_right]
    show (1 : ℝ) * (starRingEnd ℝ) ((((-k) i : ℤ)) : ℝ) = -((k i : ℤ) : ℝ)
    simp
  simp only [fderiv_torusFourier_apply, hin] at h
  show ∫ x, torusFourier (-k) x * (Dw x i : ℂ) ∂torusVolume =
    2 * Real.pi * Complex.I * (k i : ℂ) * ∫ x, torusFourier (-k) x * (w x : ℂ) ∂torusVolume
  rw [h, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  push_cast
  ring

end StationaryKFP
