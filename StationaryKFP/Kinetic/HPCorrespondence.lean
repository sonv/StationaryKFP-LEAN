/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Kinetic.HPRescaling
import StationaryKFP.Kinetic.HPForward
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Hairer–Pavliotis conclusion in the variables of the paper

The library form of the frozen converse lemma `hpDensity_iff_exists_isKineticStationaryDensity`
(manifest entry `stationary_kfp_hp_iff_v1`, ruling R8). The hypothesis of the conditional anchor
`exists_isKineticStationaryDensity_of_hpDensity`, the conclusion of Hairer–Pavliotis 2004,
Theorem 3.1, for `v = b`, `τ = ε`, `σ = √(2ε)`, written as a PDE in their variables, holds if and
only if `eq:stationary-kfp` has a normalized smooth solution `ρ` such that `e^{ν|v|²/2} ρ` has
bounded weighted derivatives of every order for every `ν ∈ (0, 1)`. The two sides correspond by
`ρ = hpRescale ε ρ_HP`, with inverse `ρ_HP = hpRescale ε⁻¹ ρ`, and `ν = δ ε` (Appendix
`app:weighted-smoothness` of `main-ndim-projection.tex`, commit `1f1676f`, l.5392–5450).

- `hpRescale_hpRescale_inv`: the inverse rescaling;
- `exists_bound_exp_mul_hpRescale`: the transfer of the weighted derivative bounds;
- `hpDensity_iff_exists_gaussianWeighted_of_pos`: the equivalence, for `ε > 0`;
- `hpDensity_iff_exists_gaussianWeighted`: the same with the standing binders of the frozen
  statement, whose type is the frozen statement as a Lean expression up to the names of its four
  unused binders (`_hn`, `_hb`, `_hb_per`, `_hb_div`); only `ε > 0` is used.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- `hpRescale ε⁻¹` is a right inverse of `hpRescale ε` for `ε > 0`; applied at `ε⁻¹` it also
gives the left inverse. -/
theorem hpRescale_hpRescale_inv {ε : ℝ} (hε : 0 < ε) (ρ : Vec n × Vec n → ℝ) :
    hpRescale ε (hpRescale ε⁻¹ ρ) = ρ := by
  funext p
  have h1 : Real.sqrt ε⁻¹ * Real.sqrt ε = 1 := by
    rw [Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.2 hε).ne']
  have h2 : ε ^ ((n : ℝ) / 2) * ε⁻¹ ^ ((n : ℝ) / 2) = 1 := by
    rw [Real.inv_rpow hε.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hε _).ne']
  simp only [hpRescale, smul_smul, h1, one_smul, ← mul_assoc, h2, one_mul]

/-- **Transfer of the weighted bounds under the rescaling.** For `c > 0` and smooth `R`: if
`e^{a|ξ|²/2} R` has its `k`-th derivative bounded by `C (1 + |ξ|)^{-N}`, then
`e^{a'|v|²/2} hpRescale c R`, `a' = a c`, has its `k`-th derivative bounded by
`C' (1 + |v|)^{-N}`. -/
theorem exists_bound_exp_mul_hpRescale {c : ℝ} (hc : 0 < c) {R : Vec n × Vec n → ℝ}
    (hR : ContDiff ℝ ∞ R) {a a' : ℝ} (haa : a' = a * c) {k N : ℕ} {C : ℝ}
    (hC : ∀ q : Vec n × Vec n, (1 + ‖q.2‖) ^ N *
      ‖iteratedFDeriv ℝ k (fun q => Real.exp (a * ‖q.2‖ ^ 2 / 2) * R q) q‖ ≤ C) :
    ∃ C' : ℝ, ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
      ‖iteratedFDeriv ℝ k (fun q => Real.exp (a' * ‖q.2‖ ^ 2 / 2) * hpRescale c R q) p‖
        ≤ C' := by
  have hr : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hrr : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hK : 0 ≤ c ^ ((n : ℝ) / 2) := Real.rpow_nonneg hc.le _
  set g : Vec n × Vec n → ℝ := fun q => Real.exp (a * ‖q.2‖ ^ 2 / 2) * R q with hg_def
  have hg : ContDiff ℝ ∞ g :=
    (Real.contDiff_exp.comp
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const 2)).mul hR
  -- the scaling `A (x, v) = (x, √c v)`
  set A : Vec n × Vec n →L[ℝ] Vec n × Vec n :=
    (ContinuousLinearMap.id ℝ (Vec n)).prodMap (Real.sqrt c • ContinuousLinearMap.id ℝ (Vec n))
    with hA_def
  have hA : ∀ q : Vec n × Vec n, A q = (q.1, Real.sqrt c • q.2) := fun q => rfl
  have hfun : (fun q => Real.exp (a' * ‖q.2‖ ^ 2 / 2) * hpRescale c R q) =
      fun q => c ^ ((n : ℝ) / 2) • (g ∘ A) q := by
    funext q
    simp only [Function.comp_apply, hA, hg_def, hpRescale, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, mul_pow, hrr, haa]
    ring_nf
  refine ⟨c ^ ((n : ℝ) / 2) * ‖A‖ ^ k * (1 + (Real.sqrt c)⁻¹) ^ N * C, fun p => ?_⟩
  have hD : iteratedFDeriv ℝ k (fun q => c ^ ((n : ℝ) / 2) • (g ∘ A) q) p =
      c ^ ((n : ℝ) / 2) • iteratedFDeriv ℝ k (g ∘ A) p :=
    iteratedFDeriv_const_smul_apply' ((hg.comp A.contDiff).contDiffAt.of_le (mod_cast le_top))
  have hnorm : ‖iteratedFDeriv ℝ k (g ∘ A) p‖ ≤ ‖iteratedFDeriv ℝ k g (A p)‖ * ‖A‖ ^ k := by
    rw [A.iteratedFDeriv_comp_right hg p (mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
    simp
  have hweight : 1 + ‖p.2‖ ≤ (1 + (Real.sqrt c)⁻¹) * (1 + ‖(A p).2‖) := by
    have h1 : 0 ≤ Real.sqrt c * ‖p.2‖ := by positivity
    have h2 : 0 ≤ (Real.sqrt c)⁻¹ := by positivity
    calc 1 + ‖p.2‖ ≤ 1 + ‖p.2‖ + (Real.sqrt c * ‖p.2‖ + (Real.sqrt c)⁻¹) := by linarith
      _ = (1 + (Real.sqrt c)⁻¹) * (1 + ‖(A p).2‖) := by
          rw [hA, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          field_simp
          ring
  calc (1 + ‖p.2‖) ^ N *
        ‖iteratedFDeriv ℝ k (fun q => Real.exp (a' * ‖q.2‖ ^ 2 / 2) * hpRescale c R q) p‖
      = (1 + ‖p.2‖) ^ N * (c ^ ((n : ℝ) / 2) * ‖iteratedFDeriv ℝ k (g ∘ A) p‖) := by
        rw [hfun, hD, norm_smul, Real.norm_of_nonneg hK]
    _ ≤ ((1 + (Real.sqrt c)⁻¹) * (1 + ‖(A p).2‖)) ^ N *
          (c ^ ((n : ℝ) / 2) * (‖iteratedFDeriv ℝ k g (A p)‖ * ‖A‖ ^ k)) := by
        gcongr
    _ = c ^ ((n : ℝ) / 2) * ‖A‖ ^ k * (1 + (Real.sqrt c)⁻¹) ^ N *
          ((1 + ‖(A p).2‖) ^ N * ‖iteratedFDeriv ℝ k g (A p)‖) := by
        rw [mul_pow]
        ring
    _ ≤ c ^ ((n : ℝ) / 2) * ‖A‖ ^ k * (1 + (Real.sqrt c)⁻¹) ^ N * C := by
        gcongr
        exact hC (A p)

/-- **The converse lemma, for `ε > 0`.** The Hairer–Pavliotis conclusion for `v = b`, `τ = ε`,
`σ = √(2ε)`, written in their variables `(x, ξ)`, holds if and only if there is a normalized
stationary kinetic density `ρ` such that `e^{ν|v|²/2} ρ` has bounded weighted derivatives of every
order for every `ν ∈ (0, 1)`. -/
theorem hpDensity_iff_exists_gaussianWeighted_of_pos (b : Vec n → Vec n) {ε : ℝ} (hε : 0 < ε) :
    (∃ ρHP : Vec n × Vec n → ℝ, ContDiff ℝ ∞ ρHP ∧ IsPeriodicInPosition ρHP ∧
      (∀ x ξ : Vec n,
        (Real.sqrt ε)⁻¹ * (-divergence (fun x' => ρHP (x', ξ) • ξ) x
            - divergence (fun ξ' => ρHP (x, ξ') • b x) ξ)
          + ε⁻¹ * (divergence (fun ξ' => ρHP (x, ξ') • ξ') ξ
            + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => ρHP (x, ξ')) ξ) = 0) ∧
      ∫ p, ρHP p ∂phaseVolume = 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 2 / Real.sqrt (2 * ε) ^ 2 → ∀ k N : ℕ, ∃ C : ℝ,
        ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
          ‖iteratedFDeriv ℝ k (fun q => Real.exp (δ * ‖q.2‖ ^ 2 / 2) * ρHP q) p‖ ≤ C) ↔
      ∃ ρ, IsKineticStationaryDensity b ε ρ ∧
        ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ k N : ℕ, ∃ C : ℝ,
          ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
            ‖iteratedFDeriv ℝ k (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) p‖ ≤ C := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hK : ε ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hrange : 2 / Real.sqrt (2 * ε) ^ 2 = ε⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  constructor
  · rintro ⟨ρHP, hsmooth, hper, hpde, hmass, hbd⟩
    refine ⟨hpRescale ε ρHP, ⟨contDiff_hpRescale hsmooth, isPeriodicInPosition_hpRescale hper,
      fun x v => ?_, ?_⟩, fun ν hν0 hν1 k N => ?_⟩
    · rw [stationaryKFPOperator_hpRescale hε (hsmooth.of_le (by simp)) x v,
        show hpForward b ε ρHP x (Real.sqrt ε • v) = 0 from hpde x _, mul_zero]
    · rw [integral_hpRescale hε]
      exact hmass
    · have hδ : ν / ε < 2 / Real.sqrt (2 * ε) ^ 2 := by
        rw [hrange, div_lt_iff₀ hε, inv_mul_cancel₀ hε.ne']
        exact hν1
      obtain ⟨C, hC⟩ := hbd (ν / ε) (div_pos hν0 hε) hδ k N
      exact exists_bound_exp_mul_hpRescale hε hsmooth (div_mul_cancel₀ ν hε.ne').symm hC
  · rintro ⟨ρ, ⟨hsmooth, hper, hpde, hmass⟩, hbd⟩
    refine ⟨hpRescale ε⁻¹ ρ, contDiff_hpRescale hsmooth, isPeriodicInPosition_hpRescale hper,
      fun x ξ => ?_, ?_, fun δ hδ0 hδ1 k N => ?_⟩
    · have h := stationaryKFPOperator_hpRescale (b := b) hε
        ((contDiff_hpRescale (ε := ε⁻¹) hsmooth).of_le (by simp)) x ((Real.sqrt ε)⁻¹ • ξ)
      rw [hpRescale_hpRescale_inv hε, hpde, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (neg_ne_zero.2 hK)
    · rw [integral_hpRescale (inv_pos.2 hε)]
      exact hmass
    · have hν : δ * ε < 1 := by
        rw [hrange] at hδ1
        have h := mul_lt_mul_of_pos_right hδ1 hε
        rwa [inv_mul_cancel₀ hε.ne'] at h
      obtain ⟨C, hC⟩ := hbd (δ * ε) (mul_pos hδ0 hε) hν k N
      exact exists_bound_exp_mul_hpRescale (inv_pos.2 hε) hsmooth
        (mul_inv_cancel_right₀ hε.ne' δ).symm hC

/-- **The converse lemma** (library form of `hpDensity_iff_exists_isKineticStationaryDensity`):
the frozen statement, with its standing binders, of which only `ε > 0` is used; the other four
are named `_hn`, `_hb`, `_hb_per` and `_hb_div`, so the type is the frozen one up to binder
names. -/
theorem hpDensity_iff_exists_gaussianWeighted (_hn : 2 ≤ n) (b : Vec n → Vec n)
    (_hb : ContDiff ℝ ∞ b) (_hb_per : IsPeriodic b) (_hb_div : ∀ x, divergence b x = 0) (ε : ℝ)
    (hε : 0 < ε) :
    (∃ ρHP : Vec n × Vec n → ℝ, ContDiff ℝ ∞ ρHP ∧ IsPeriodicInPosition ρHP ∧
      (∀ x ξ : Vec n,
        (Real.sqrt ε)⁻¹ * (-divergence (fun x' => ρHP (x', ξ) • ξ) x
            - divergence (fun ξ' => ρHP (x, ξ') • b x) ξ)
          + ε⁻¹ * (divergence (fun ξ' => ρHP (x, ξ') • ξ') ξ
            + Real.sqrt (2 * ε) ^ 2 / 2 * Δ (fun ξ' => ρHP (x, ξ')) ξ) = 0) ∧
      ∫ p, ρHP p ∂phaseVolume = 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < 2 / Real.sqrt (2 * ε) ^ 2 → ∀ k N : ℕ, ∃ C : ℝ,
        ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
          ‖iteratedFDeriv ℝ k (fun q => Real.exp (δ * ‖q.2‖ ^ 2 / 2) * ρHP q) p‖ ≤ C) ↔
      ∃ ρ, IsKineticStationaryDensity b ε ρ ∧
        ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ k N : ℕ, ∃ C : ℝ,
          ∀ p : Vec n × Vec n, (1 + ‖p.2‖) ^ N *
            ‖iteratedFDeriv ℝ k (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) p‖ ≤ C :=
  hpDensity_iff_exists_gaussianWeighted_of_pos b hε

end StationaryKFP
