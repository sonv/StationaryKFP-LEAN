/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import StationaryKFP.Torus.Lattice

/-!
# Uniqueness of Fourier coefficients on `𝕋ⁿ`

A continuous `ℤⁿ`-periodic function `g : ℝⁿ → ℂ` whose Fourier coefficients on the cell all
vanish is zero (`eq_zero_of_torusFourierCoeff_eq_zero`). This module is infrastructure, no graph
node. It is part of the construction of the normalized solution of `eq:stationary-approx` of
`main-ndim-projection.tex` (commit `1f1676f`, l.228–231); the existence proof
(`StationaryKFP.Macroscopic.StationaryExistence`) applies it to the complex function `∇·(uF) − εΔu`,
for the Fourier series `u` of the Galerkin limit, whose Fourier coefficients all vanish.

The Fourier layer, to which this module belongs, and the Galerkin limit are the Lean-only
route "Fredholm or Galerkin existence for the `u` companion" of ruling R6. They replace the
Krein–Rutman theorem and elliptic regularity cited at l.232–237, and nothing assumes
either.

The proof descends `g`, by periodicity, to a continuous function `G` on Mathlib's
`UnitAddTorus (Fin n) = (ℝ/ℤ)ⁿ`, through the open quotient map
`Pi.map fun _ => QuotientAddGroup.mk` and a right inverse of it (`Function.surjInv`), and applies
to `G` the Fourier theory of `Mathlib/Analysis/Fourier/AddCircleMulti.lean`. Mathlib's
`UnitAddTorus` is used only through this continuous lift, never as a measure space: no integral
over it is taken here, and the Fourier coefficient `UnitAddTorus.mFourierCoeff G k` is rewritten
at once by `UnitAddTorus.mFourierCoeff_eq_integral` as an integral over the box `(0, 1]ⁿ` of
`Fin n → ℝ`. There the integrand is that of `torusFourierCoeff g k`, and
`PiLp.volume_preserving_toLp` and a null set carry the box to the cube of `torusVolume`. So the
local measure instance on `UnitAddCircle` through which that file defines
`UnitAddTorus.mFourierCoeff` is never used here. The coefficients of `G` then vanish, hence are
summable, and the convergence of the Fourier series of a continuous function with summable
coefficients (`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`, with `HasSum.unique`)
gives `g x = 0` at every point.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ`. -/
private abbrev proj : (Fin n → ℝ) → UnitAddTorus (Fin n) :=
  Pi.map fun _ => (QuotientAddGroup.mk : ℝ → UnitAddCircle)

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ` is an open quotient map. -/
private theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj (n := n)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- The function on the torus induced by `g`, through a chosen preimage. -/
private noncomputable def lift (g : Vec n → ℂ) (y : UnitAddTorus (Fin n)) : ℂ :=
  g (WithLp.toLp 2 (Function.surjInv (isOpenQuotientMap_proj (n := n)).surjective y))

/-- For periodic `g`, the induced function on the torus takes the value `g x` at the class of
`x`: two preimages of a point differ by a lattice vector. -/
private theorem lift_proj {g : Vec n → ℂ} (hg : IsPeriodic g) (x : Fin n → ℝ) :
    lift g (proj x) = g (WithLp.toLp 2 x) := by
  set y := Function.surjInv (isOpenQuotientMap_proj (n := n)).surjective (proj x)
  have hy : proj y = proj x := Function.surjInv_eq _ _
  have hm : ∀ i, ∃ m : ℤ, y i = x i + m := by
    intro i
    have h1 : ((y i : ℝ) : UnitAddCircle) = ((x i : ℝ) : UnitAddCircle) := congrFun hy i
    have h2 : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h1, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h2
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩
  choose m hm using hm
  have e : (WithLp.toLp 2 y : Vec n) = WithLp.toLp 2 x + latticeVec m := by
    ext i
    simp [latticeVec, hm i]
  show g (WithLp.toLp 2 y) = _
  rw [e, hg]

/-- The function on the torus induced by a continuous periodic `g` is continuous. -/
private theorem continuous_lift {g : Vec n → ℂ} (hg : Continuous g) (hper : IsPeriodic g) :
    Continuous (lift g) := by
  rw [← (isOpenQuotientMap_proj (n := n)).continuous_comp_iff]
  have e : lift g ∘ proj = g ∘ WithLp.toLp 2 := funext (lift_proj hper)
  rw [e]
  exact hg.comp (PiLp.continuous_toLp 2 _)

/-- The character `mFourier k` at `proj x` is `e_k (toLp x)`. -/
private theorem mFourier_proj (k : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier k (proj x) = torusFourier k (WithLp.toLp 2 x) := by
  have hin : ⟪latticeVec k, WithLp.toLp 2 x⟫ = ∑ i, (k i : ℝ) * x i := by
    show ⟪(WithLp.toLp 2 fun i => (k i : ℝ) : Vec n), WithLp.toLp 2 x⟫ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  show ∏ i, fourier (k i) ((x i : ℝ) : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I *
    (⟪latticeVec k, WithLp.toLp 2 x⟫ : ℂ))
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum, hin]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Fourier coefficients of the induced function on the torus are those of `g` on the
cell. -/
private theorem mFourierCoeff_lift {g : Vec n → ℂ} (hper : IsPeriodic g) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (lift g) k = torusFourierCoeff g k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral (lift g) k 0]
  have hint : ∀ x : Fin n → ℝ, UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) •
      lift g (fun i => (x i : UnitAddCircle)) =
        torusFourier (-k) (WithLp.toLp 2 x) * g (WithLp.toLp 2 x) := by
    intro x
    rw [smul_eq_mul]
    exact congrArg₂ (· * ·) (mFourier_proj (-k) x) (lift_proj hper x)
  simp_rw [hint]
  have hset : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by
    ext x
    simp
  rw [hset]
  have h1 := (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun x => torusFourier (-k) x * g x) unitCube
  have h2 : (WithLp.toLp 2 ⁻¹' (unitCube : Set (Vec n))) = Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext y
    show (∀ i, (WithLp.toLp 2 y : Vec n) i ∈ Ioo (0 : ℝ) 1) ↔ y ∈ Set.pi univ fun _ => Ioo 0 1
    simp
  have h3 : (Set.pi univ fun _ => Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Set.pi univ fun _ => Ioc (0 : ℝ) 1 : Set (Fin n → ℝ)) := by
    have hoo := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    have hoc := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    simp only [Pi.zero_apply, Pi.one_apply] at hoo hoc
    rw [volume_pi]
    exact hoo.trans hoc.symm
  rw [h2, setIntegral_congr_set h3] at h1
  show _ = ∫ x, torusFourier (-k) x * g x ∂(volume.restrict unitCube)
  rw [← h1]

/-- **Uniqueness of Fourier coefficients** (infrastructure, no graph node): a continuous
`ℤⁿ`-periodic `g : ℝⁿ → ℂ` whose Fourier coefficients on the cell all vanish is zero. Route: `g`
descends to `G ∈ C(UnitAddTorus (Fin n), ℂ)` with `G (fun i => (x i : UnitAddCircle)) = g x`, by
periodicity, through the open quotient map `Pi.map fun _ => QuotientAddGroup.mk` and a right
inverse `Function.surjInv`; `UnitAddTorus.mFourierCoeff G k = torusFourierCoeff g k` by
`UnitAddTorus.mFourierCoeff_eq_integral` with `a = 0` (the box `(0, 1]ⁿ`, equal to the cube of
`torusVolume` up to a null set, through `PiLp.volume_preserving_toLp` and
`MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`); so the coefficients of `G` vanish,
are summable, and `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` with `HasSum.unique`
gives `g x = 0` at each point (`Mathlib/Analysis/Fourier/AddCircleMulti.lean`). -/
theorem eq_zero_of_torusFourierCoeff_eq_zero {g : Vec n → ℂ} (hg : Continuous g)
    (hg_per : IsPeriodic g) (h : ∀ k, torusFourierCoeff g k = 0) : g = 0 := by
  set G : C(UnitAddTorus (Fin n), ℂ) := ⟨lift g, continuous_lift hg hg_per⟩
  have hc : ∀ k, UnitAddTorus.mFourierCoeff (⇑G) k = 0 := fun k =>
    (mFourierCoeff_lift hg_per k).trans (h k)
  have hsum : Summable (UnitAddTorus.mFourierCoeff (⇑G)) := by
    have e : UnitAddTorus.mFourierCoeff (⇑G) = fun _ => 0 := funext hc
    rw [e]
    exact summable_zero
  have hG := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
  funext x
  have e := lift_proj hg_per (WithLp.ofLp x)
  rw [WithLp.toLp_ofLp] at e
  have h0 := hG (proj (WithLp.ofLp x))
  simp only [hc, zero_smul] at h0
  have h1 : G (proj (WithLp.ofLp x)) = 0 := h0.unique hasSum_zero
  rw [Pi.zero_apply, ← e]
  exact h1

end StationaryKFP
