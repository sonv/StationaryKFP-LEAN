/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Hairer–Pavliotis rescaling

Graph node `app:weighted-smoothness#hp-rescaling` (Appendix `app:weighted-smoothness` of
`main-ndim-projection.tex`, commit `1f1676f`, l.5377–5423): the conjugation of the generator of
Hairer and Pavliotis (2004) and the mass-preserving change of variables `ξ = √ε v`.

In the velocity variable `ξ` of Hairer and Pavliotis, the generator is
`L_HP = τ^{-1/2} (ξ·∇ₓ + b(x)·∇_ξ) + τ⁻¹ (−ξ·∇_ξ + (σ²/2) Δ_ξ)` (`hpGenerator`, l.5377–5391).
With `τ = ε`, `σ = √(2ε)` and `ξ = √ε v` (l.5392–5398), a function `Φ(x, ξ) = f(x, ξ/√ε)`
satisfies `L_HP Φ(x, √ε v) = v·∇ₓf + ε⁻¹ (b(x) − v)·∇ᵥf + ε⁻¹ Δᵥf`
(`hpGenerator_rescale`, l.5399–5414). A density `ρ_HP(x, ξ)` corresponds to
`ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` (`hpRescale`, l.5415–5423). This change of variables has
Jacobian `ε^{n/2}`, so it preserves the total mass on `𝕋ⁿ × ℝⁿ` (`integral_hpRescale`), and it
preserves smoothness (`contDiff_hpRescale`) and `ℤⁿ`-periodicity in `x`
(`isPeriodicInPosition_hpRescale`).

The mass identity needs no integrability hypothesis: when `ρ_HP` is not integrable, neither is
its rescaling, and both integrals vanish by the convention of the Bochner integral.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The Hairer–Pavliotis generator
`L_HP Φ = τ^{-1/2} (ξ·∇ₓΦ + b(x)·∇_ξΦ) + τ⁻¹ (−ξ·∇_ξΦ + (σ²/2) Δ_ξΦ)` at `p = (x, ξ)`
(graph node `app:weighted-smoothness#hp-rescaling`, l.5377–5391). -/
def hpGenerator (b : Vec n → Vec n) (τ σ : ℝ) (Φ : Vec n × Vec n → ℝ) (p : Vec n × Vec n) :
    ℝ :=
  (Real.sqrt τ)⁻¹ * (⟪p.2, ∇ (fun x => Φ (x, p.2)) p.1⟫ + ⟪b p.1, ∇ (fun ξ => Φ (p.1, ξ)) p.2⟫)
    + τ⁻¹ * (-⟪p.2, ∇ (fun ξ => Φ (p.1, ξ)) p.2⟫ + σ ^ 2 / 2 * Δ (fun ξ => Φ (p.1, ξ)) p.2)

/-- The rescaled density `ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` of a density `ρ_HP(x, ξ)` in the
Hairer–Pavliotis variables (graph node `app:weighted-smoothness#hp-rescaling`, l.5415–5423). -/
def hpRescale (ε : ℝ) (ρHP : Vec n × Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  ε ^ ((n : ℝ) / 2) * ρHP (p.1, Real.sqrt ε • p.2)

/-- The velocity gradient of `ξ ↦ f(x, c ξ)` at `ξ` is `c ∇ᵥf(x, c ξ)`. -/
private lemma gradient_slice_comp_smul (f : Vec n × Vec n → ℝ) (x : Vec n) (c : ℝ)
    (ξ : Vec n) : ∇ (fun ξ => f (x, c • ξ)) ξ = c • ∇ (fun v => f (x, v)) (c • ξ) := by
  have h := fderiv_comp_smul (f := fun v : Vec n => f (x, v)) (x := ξ) c
  simp only [gradient]
  rw [h]
  simp

/-- The velocity Laplacian of `ξ ↦ f(x, c ξ)` at `ξ` is `c² Δᵥf(x, c ξ)`. -/
private lemma laplacian_slice_comp_smul {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec n) (c : ℝ) (ξ : Vec n) :
    Δ (fun ξ => f (x, c • ξ)) ξ = c ^ 2 * Δ (fun v => f (x, v)) (c • ξ) := by
  have hg : ContDiff ℝ 2 (fun v : Vec n => f (x, v)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have h := iteratedFDeriv_comp_const_smul (i := 2) c hg
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, h,
    Finset.mul_sum]
  simp

/-- With `τ = ε`, `σ = √(2ε)` and `Φ(x, ξ) = f(x, ξ/√ε)`, the Hairer–Pavliotis generator at
`ξ = √ε v` is the kinetic generator `v·∇ₓf + ε⁻¹ (b(x) − v)·∇ᵥf + ε⁻¹ Δᵥf`
(graph node `app:weighted-smoothness#hp-rescaling`, l.5392–5414). -/
theorem hpGenerator_rescale {b : Vec n → Vec n} {ε : ℝ} (hε : 0 < ε) {f : Vec n × Vec n → ℝ}
    (hf : ContDiff ℝ 2 f) (x v : Vec n) :
    hpGenerator b ε (Real.sqrt (2 * ε)) (fun q => f (q.1, (Real.sqrt ε)⁻¹ • q.2))
        (x, Real.sqrt ε • v) =
      ⟪v, ∇ (fun x' => f (x', v)) x⟫ + ε⁻¹ * ⟪b x - v, ∇ (fun v' => f (x, v')) v⟫
        + ε⁻¹ * Δ (fun v' => f (x, v')) v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = ε :=
    ⟨Real.sqrt ε, Real.sqrt_pos.2 hε, Real.sq_sqrt hε.le⟩
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs.le
  have h2 : Real.sqrt (2 * s ^ 2) ^ 2 = 2 * s ^ 2 := Real.sq_sqrt (by positivity)
  simp only [hpGenerator, hsq, inv_smul_smul₀ hs.ne', gradient_slice_comp_smul,
    laplacian_slice_comp_smul hf, real_inner_smul_left, real_inner_smul_right, inner_sub_left, h2]
  field_simp
  ring

/-- The rescaling `ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` preserves the total mass on `𝕋ⁿ × ℝⁿ`: the
change of variables `ξ = √ε v` has Jacobian `ε^{n/2}`
(graph node `app:weighted-smoothness#hp-rescaling`, l.5415–5423). -/
theorem integral_hpRescale {ε : ℝ} (hε : 0 < ε) (ρHP : Vec n × Vec n → ℝ) :
    ∫ p, hpRescale ε ρHP p ∂phaseVolume = ∫ p, ρHP p ∂phaseVolume := by
  have hc : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  let T : Vec n × Vec n ≃ᵐ Vec n × Vec n :=
    (MeasurableEquiv.refl (Vec n)).prodCongr (MeasurableEquiv.smul₀ (Real.sqrt ε) hc.ne')
  have hphase : (phaseVolume : Measure (Vec n × Vec n)) =
      (volume.restrict unitCube).prod volume := by
    rw [phaseVolume, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hmap : Measure.map T phaseVolume =
      ENNReal.ofReal |((Real.sqrt ε) ^ n)⁻¹| • phaseVolume := by
    rw [hphase]
    have hT : (T : Vec n × Vec n → Vec n × Vec n) = Prod.map id (Real.sqrt ε • ·) := rfl
    rw [hT, ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul _), Measure.map_id,
      Measure.map_addHaar_smul _ hc.ne', finrank_euclideanSpace_fin, Measure.prod_smul_right]
  have hpow : ε ^ ((n : ℝ) / 2) = Real.sqrt ε ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    ring_nf
  calc ∫ p, hpRescale ε ρHP p ∂phaseVolume
      = ε ^ ((n : ℝ) / 2) * ∫ p, ρHP (T p) ∂phaseVolume := by
        simp only [hpRescale]
        rw [integral_const_mul]
        rfl
    _ = ε ^ ((n : ℝ) / 2) * ∫ p, ρHP p ∂(Measure.map T phaseVolume) := by
        rw [integral_map_equiv]
    _ = ∫ p, ρHP p ∂phaseVolume := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
          ← mul_assoc, hpow, abs_of_pos (inv_pos.2 (pow_pos hc n)),
          mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]

/-- The rescaling `ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` preserves smoothness
(graph node `app:weighted-smoothness#hp-rescaling`, l.5415–5423). -/
theorem contDiff_hpRescale {ε : ℝ} {ρHP : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρHP) :
    ContDiff ℝ ∞ (hpRescale ε ρHP) :=
  contDiff_const.mul (hρ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _)))

/-- The rescaling `ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v)` preserves `ℤⁿ`-periodicity in the position
(graph node `app:weighted-smoothness#hp-rescaling`, l.5415–5423). -/
theorem isPeriodicInPosition_hpRescale {ε : ℝ} {ρHP : Vec n × Vec n → ℝ}
    (hρ : IsPeriodicInPosition ρHP) : IsPeriodicInPosition (hpRescale ε ρHP) := by
  intro z x v
  simp only [hpRescale, hρ z x (Real.sqrt ε • v)]

end StationaryKFP
