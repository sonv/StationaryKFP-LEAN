/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice

/-!
# Fourier series on the cell: the shared definitions

The definitions shared by the modules that construct the normalized solution of
`eq:stationary-approx` of `main-ndim-projection.tex` (commit `1f1676f`, l.228–237) by a
Galerkin argument on Fourier coefficients, the Lean-only route "Fredholm or Galerkin existence
for the `u` companion" of ruling R6. This module is infrastructure, with no graph node.
Functions on `𝕋ⁿ = ℝⁿ/ℤⁿ` are `ℤⁿ`-periodic functions on `ℝⁿ = Vec n`, integrals over `𝕋ⁿ` are
integrals over the open unit cube (`torusVolume`, of mass one), and the frequencies are the
integer vectors `k : Fin n → ℤ`, with `|k| = ‖latticeVec k‖` (the Euclidean norm, so that
`|k|² = Σᵢ kᵢ²`).

* `torusFourier k`: the character `e_k(x) = exp(2πi ⟨k, x⟩)`.
* `torusFourierCoeff f k`: the Fourier coefficient `f̂(k) = ∫_{𝕋ⁿ} e_{−k}(x) f(x) dx`.
* `torusFourierSeries a`: the Fourier series `Σ_k a_k e_k(x)`.
* `IsRapidDecay a`: `Σ_k (1 + |k|)^s |a_k| < ∞` for every `s ∈ ℕ`.

It also proves the elementary facts that several modules use: `e_0 = 1`, `e_{k+m} = e_k e_m`,
`|e_k| = 1`, the periodicity and smoothness of `e_k`, its derivative
`∂_v e_k = 2πi ⟨k, v⟩ e_k`, and the trivial bound `|f̂(k)| ≤ sup |f|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Definitions -/

/-- The character `e_k(x) = exp(2πi ⟨k, x⟩)` of `𝕋ⁿ`, for `k ∈ ℤⁿ` and `x ∈ ℝⁿ`, where
`⟨k, x⟩ = Σᵢ kᵢ xᵢ` is the inner product of `latticeVec k` and `x`. -/
def torusFourier (k : Fin n → ℤ) (x : Vec n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec k, x⟫ : ℂ))

/-- The Fourier coefficient `f̂(k) = ∫_{𝕋ⁿ} e_{−k}(x) f(x) dx` of `f : ℝⁿ → ℂ`, the integral
over the open unit cube (`torusVolume`). It is a Bochner integral, hence `0` when
`x ↦ e_{−k}(x) f(x)` is not integrable on the cell; the results that evaluate it assume `f`
integrable there (for example continuous). -/
def torusFourierCoeff (f : Vec n → ℂ) (k : Fin n → ℤ) : ℂ :=
  ∫ x, torusFourier (-k) x * f x ∂torusVolume

/-- The Fourier series `Σ_k a_k e_k(x)` with coefficients `a : ℤⁿ → ℂ`. It is a `tsum`, hence
`0` at `x` when the family `k ↦ a_k e_k(x)` is not summable; the results that evaluate it assume
`Σ_k |a_k| < ∞` (for example `IsRapidDecay a`), under which the series converges absolutely and
uniformly. -/
def torusFourierSeries (a : (Fin n → ℤ) → ℂ) (x : Vec n) : ℂ :=
  ∑' k, a k * torusFourier k x

/-- The coefficients `a : ℤⁿ → ℂ` decay rapidly: `Σ_k (1 + |k|)^s |a_k| < ∞` for every `s ∈ ℕ`,
where `|k| = ‖latticeVec k‖` is the Euclidean norm of `k`. -/
def IsRapidDecay (a : (Fin n → ℤ) → ℂ) : Prop :=
  ∀ s : ℕ, Summable fun k => (1 + ‖latticeVec k‖) ^ s * ‖a k‖

/-! ## The characters -/

/-- `e_0 = 1`. -/
theorem torusFourier_zero (x : Vec n) : torusFourier 0 x = 1 := by
  have h : latticeVec (0 : Fin n → ℤ) = 0 := by
    ext i
    simp [latticeVec]
  show Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec (0 : Fin n → ℤ), x⟫ : ℂ)) = 1
  rw [h, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- `e_{k+m} = e_k e_m`. -/
theorem torusFourier_add (k m : Fin n → ℤ) (x : Vec n) :
    torusFourier (k + m) x = torusFourier k x * torusFourier m x := by
  show Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec (k + m), x⟫ : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec k, x⟫ : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec m, x⟫ : ℂ))
  rw [← Complex.exp_add, latticeVec_add, inner_add_left, Complex.ofReal_add, mul_add]

/-- `|e_k(x)| = 1`. -/
theorem norm_torusFourier (k : Fin n → ℤ) (x : Vec n) : ‖torusFourier k x‖ = 1 := by
  show ‖Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec k, x⟫ : ℂ))‖ = 1
  rw [show 2 * Real.pi * Complex.I * (⟪latticeVec k, x⟫ : ℂ) =
    ((2 * Real.pi * ⟪latticeVec k, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The character `e_k` is `ℤⁿ`-periodic: `⟨k, z⟩ ∈ ℤ` for `z ∈ ℤⁿ`. -/
theorem isPeriodic_torusFourier (k : Fin n → ℤ) : IsPeriodic (torusFourier k) := by
  intro z x
  have hz : ⟪latticeVec k, latticeVec z⟫ = ((∑ i, k i * z i : ℤ) : ℝ) := by
    simp [latticeVec, PiLp.inner_apply, mul_comm]
  show Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec k, x + latticeVec z⟫ : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (⟪latticeVec k, x⟫ : ℂ))
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add, hz]
  rw [show 2 * Real.pi * Complex.I * (((∑ i, k i * z i : ℤ) : ℝ) : ℂ) =
    ((∑ i, k i * z i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The derivative of the character: `D e_k(x) = 2πi e_k(x) ⟨k, ·⟩`. -/
theorem hasFDerivAt_torusFourier (k : Fin n → ℤ) (x : Vec n) :
    HasFDerivAt (torusFourier k)
      ((2 * Real.pi * Complex.I * torusFourier k x) •
        (Complex.ofRealCLM.comp (innerSL ℝ (latticeVec k)))) x := by
  have h : HasFDerivAt (fun y : Vec n => 2 * Real.pi * Complex.I * (⟪latticeVec k, y⟫ : ℂ))
      ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (latticeVec k)))) x :=
    ((Complex.ofRealCLM.comp (innerSL ℝ (latticeVec k))).hasFDerivAt).const_mul _
  have h2 := h.cexp
  rw [smul_smul, mul_comm (Complex.exp _)] at h2
  exact h2

/-- The directional derivative of the character: `∂_v e_k(x) = 2πi ⟨k, v⟩ e_k(x)`. -/
theorem fderiv_torusFourier_apply (k : Fin n → ℤ) (x v : Vec n) :
    fderiv ℝ (torusFourier k) x v =
      2 * Real.pi * Complex.I * (⟪latticeVec k, v⟫ : ℂ) * torusFourier k x := by
  rw [(hasFDerivAt_torusFourier k x).fderiv]
  show 2 * Real.pi * Complex.I * torusFourier k x * (⟪latticeVec k, v⟫ : ℂ) = _
  ring

/-- The character `e_k` is smooth. -/
theorem contDiff_torusFourier (k : Fin n → ℤ) : ContDiff ℝ ∞ (torusFourier k) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (innerSL ℝ (latticeVec k)).contDiff)).cexp

/-! ## The trivial bound -/

/-- **The trivial bound** `|f̂(k)| ≤ sup |f|`: `|e_{−k}| = 1` and `𝕋ⁿ` has mass one. -/
theorem norm_torusFourierCoeff_le {f : Vec n → ℂ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C)
    (k : Fin n → ℤ) : ‖torusFourierCoeff f k‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (torusVolume : Measure (Vec n)))
    (f := fun x => torusFourier (-k) x * f x) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [norm_mul, norm_torusFourier, one_mul]; exact hf x)
  have h1 : (torusVolume : Measure (Vec n)).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one]
  rw [h1, mul_one] at h
  exact h

end StationaryKFP
