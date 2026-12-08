/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.CorrectedFlux
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.IntegrationByParts

/-!
# Kato's bound for periodic solutions of the stationary corrected equation

The first step of **the Kato–Hopf route**, a proof route approved by ruling R6.
The Kato–Hopf route proves that every normalized smooth solution of `eq:stationary-approx`
(`main-ndim-projection.tex`, commit `1f1676f`, l.228–231) is positive, and that it is unique,
without the Krein–Rutman theorem, the strong maximum principle or elliptic regularity, which the
source cites at l.232–237. Kato's bound is not in the source and has no graph node of its own: it
is the first of the three steps (Kato's bound, the nodal lemma, the Hopf lemma) by which the
Kato–Hopf route replaces that citation.

Write `𝓛 w = ∇·(F w) − ε Δw` for the operator of `eq:stationary-approx`
(`stationaryCorrectedOperator`), where `F = b − ε (D_x b) b` is the corrected drift, and
`Φ_δ(s) = √(s² + δ²)` for `δ > 0`, so that `Φ_δ'(s) = s/√(s² + δ²)`,
`Φ_δ(s) − s Φ_δ'(s) = δ²/√(s² + δ²)` and `Φ_δ''(s) = δ²/(s² + δ²)^{3/2}`. The module proves:
- `stationaryCorrectedOperator_sqrt_sq_add_sq`, the chain rule
  `𝓛(Φ_δ ∘ u) = Φ_δ'(u) 𝓛u + (Φ_δ(u) − u Φ_δ'(u)) ∇·F − ε Φ_δ''(u) |∇u|²` for smooth `b` and `u`;
- `mul_integral_kato_eq`, Kato's identity
  `ε ∫_{𝕋ⁿ} δ²|∇u|²/(u² + δ²)^{3/2} = ∫_{𝕋ⁿ} (δ²/√(u² + δ²)) ∇·F` for a periodic solution `u`:
  `𝓛(Φ_δ ∘ u)` is the divergence of the periodic flux `F (Φ_δ ∘ u) − ε ∇(Φ_δ ∘ u)`, so its
  integral over `𝕋ⁿ` vanishes, and `𝓛u = 0`;
- `exists_integral_kato_le`, Kato's bound `∫_{𝕋ⁿ} δ|∇u|²/(u² + δ²)^{3/2} ≤ ‖∇·F‖_∞/ε` for every
  `δ > 0` and every periodic solution `u`, from `0 ≤ δ²/√(u² + δ²) ≤ δ` and `|𝕋ⁿ| = 1`.

Nothing here assumes the Krein–Rutman theorem, a maximum principle, elliptic regularity, or an
existence, positivity or uniqueness statement for solutions of `eq:stationary-approx`.
-/

public section

open MeasureTheory Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The function `Φ_δ(s) = √(s² + δ²)` -/

private theorem sq_add_sq_pos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 < s ^ 2 + δ ^ 2 := by
  positivity

private theorem sqrt_sq_add_sq_pos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 < Real.sqrt (s ^ 2 + δ ^ 2) :=
  Real.sqrt_pos.2 (sq_add_sq_pos hδ s)

private theorem sq_sqrt_sq_add_sq {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Real.sqrt (s ^ 2 + δ ^ 2) ^ 2 = s ^ 2 + δ ^ 2 :=
  Real.sq_sqrt (sq_add_sq_pos hδ s).le

/-- `Φ_δ` is smooth. -/
private theorem contDiff_sqrt_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun s => (sq_add_sq_pos hδ s).ne'

/-- `Φ_δ'(s) = s/√(s² + δ²)`. -/
private theorem hasDerivAt_sqrt_sq_add_sq {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2)) (s / Real.sqrt (s ^ 2 + δ ^ 2)) s := by
  have h := HasDerivAt.sqrt (HasDerivAt.add_const (δ ^ 2) (hasDerivAt_pow 2 s))
    (sq_add_sq_pos hδ s).ne'
  convert h using 1
  field_simp
  ring

private theorem deriv_sqrt_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    deriv (fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2)) = fun s => s / Real.sqrt (s ^ 2 + δ ^ 2) :=
  funext fun s => (hasDerivAt_sqrt_sq_add_sq hδ s).deriv

/-- `Φ_δ''(s) = δ²/(s² + δ²)^{3/2}`. -/
private theorem deriv_deriv_sqrt_sq_add_sq {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (deriv fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2)) s =
      δ ^ 2 / Real.sqrt (s ^ 2 + δ ^ 2) ^ 3 := by
  have hS := sqrt_sq_add_sq_pos hδ s
  rw [deriv_sqrt_sq_add_sq hδ,
    ((hasDerivAt_id' s).fun_div (hasDerivAt_sqrt_sq_add_sq hδ s) hS.ne').deriv]
  field_simp
  rw [sq_sqrt_sq_add_sq hδ s]
  ring

/-- `Φ_δ(s) − s Φ_δ'(s) = δ²/√(s² + δ²) ≤ δ`. -/
private theorem div_sqrt_sq_add_sq_le {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    δ ^ 2 / Real.sqrt (s ^ 2 + δ ^ 2) ≤ δ := by
  have hS := sqrt_sq_add_sq_pos hδ s
  have hδS : δ ≤ Real.sqrt (s ^ 2 + δ ^ 2) :=
    (Real.le_sqrt hδ.le (sq_add_sq_pos hδ s).le).2 (by nlinarith [sq_nonneg s])
  rw [div_le_iff₀ hS]
  nlinarith

/-! ### Continuity, periodicity and integrals on `𝕋ⁿ` -/

/-- A continuous function is integrable on `𝕋ⁿ`: the unit cube lies in the compact `[0,1]ⁿ`.
(A private copy of the helper of `StationaryKFP.Macroscopic.ConstantFlowUniqueness`.) -/
private theorem integrable_torus_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume := by
  have hK : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine (hg.continuousOn.integrableOn_compact hK).mono_set fun x hx => ?_
  exact ⟨WithLp.ofLp x, mem_univ_pi.2 fun i => Ioo_subset_Icc_self (hx i), WithLp.toLp_ofLp _ _⟩

/-- The divergence of a `C¹` vector field is continuous. -/
private theorem continuous_divergence {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  have h : ∀ i, Continuous fun x => fderiv ℝ F x (EuclideanSpace.single i 1) := fun i =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp (h i)

/-- The divergence of a periodic vector field is periodic. -/
private theorem isPeriodic_divergence {F : Vec n → Vec n} (hF : IsPeriodic F) :
    IsPeriodic (divergence F) := fun z x => by
  simp only [divergence, isPeriodic_fderiv hF z x]

/-- The corrected drift `F = b − ε (D_x b) b` of a periodic flow is periodic. -/
private theorem isPeriodic_correctedDrift {b : Vec n → Vec n} (hb : IsPeriodic b) (ε : ℝ) :
    IsPeriodic (correctedDrift b ε) := fun z x => by
  simp only [correctedDrift, hb z x, hb.isPeriodic_acceleration z x]

/-- For smooth periodic `b` and `w`, `𝓛 w = ∇·(F w − ε ∇w)` has integral zero over `𝕋ⁿ`. -/
private theorem integral_stationaryCorrectedOperator_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {w : Vec n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsPeriodic w) :
    ∫ x, stationaryCorrectedOperator b ε w x ∂torusVolume = 0 := by
  have hG : ContDiff ℝ ∞ (correctedFlux b ε w) :=
    (hw.smul (contDiff_correctedDrift hb ε)).sub ((contDiff_gradient hw).const_smul ε)
  have hG_per : IsPeriodic (correctedFlux b ε w) := fun z x => by
    simp only [correctedFlux, hw_per z x, isPeriodic_correctedDrift hb_per ε z x,
      isPeriodic_gradient hw_per z x]
  have hGi : ∀ i, ContDiff ℝ ∞ fun y => correctedFlux b ε w y i := (contDiff_piLp 2).1 hG
  have hGi_per : ∀ i, IsPeriodic fun y => correctedFlux b ε w y i := fun i z x => by
    simp only [hG_per z x]
  have hcoord : ∀ x, stationaryCorrectedOperator b ε w x =
      ∑ i, fderiv ℝ (fun y => correctedFlux b ε w y i) x (EuclideanSpace.single i 1) := by
    intro x
    rw [← divergence_correctedFlux hb ε hw x, divergence]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hasFDerivAt_coord ((hG.differentiable (by simp)) x).hasFDerivAt i).fderiv]
    rfl
  rw [integral_congr_ae (ae_of_all _ hcoord), integral_finsetSum _ fun i _ =>
    integrable_torus_of_continuous (((hGi i).continuous_fderiv (by simp)).clm_apply
      continuous_const)]
  exact Finset.sum_eq_zero fun i _ =>
    integral_fderiv_eq_zero_of_isPeriodic ((hGi i).of_le (by simp)) (hGi_per i) _

/-! ### Kato's identity and Kato's bound -/

/-- **The corrected operator applied to `Φ_δ ∘ u`** (a step toward Kato's bound in the Kato–Hopf
route). For smooth `b` and `u`, every real `ε` and `δ > 0`, with
`Φ_δ(s) = √(s² + δ²)` and `F = b − ε (D_x b) b`, the operator `𝓛` of `eq:stationary-approx`
(`main-ndim-projection.tex`, l.228–231) satisfies
`𝓛(Φ_δ ∘ u) = Φ_δ'(u) 𝓛u + (Φ_δ(u) − u Φ_δ'(u)) ∇·F − ε Φ_δ''(u) |∇u|²`, where
`Φ_δ'(u) = u/√(u² + δ²)`, `Φ_δ(u) − u Φ_δ'(u) = δ²/√(u² + δ²)` and
`Φ_δ''(u) = δ²/(u² + δ²)^{3/2}`. -/
theorem stationaryCorrectedOperator_sqrt_sq_add_sq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (ε : ℝ) {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) {δ : ℝ} (hδ : 0 < δ) (x : Vec n) :
    stationaryCorrectedOperator b ε (fun y => Real.sqrt (u y ^ 2 + δ ^ 2)) x =
      u x / Real.sqrt (u x ^ 2 + δ ^ 2) * stationaryCorrectedOperator b ε u x
        + δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) * divergence (correctedDrift b ε) x
        - ε * (δ ^ 2 * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3) := by
  have hΦ := contDiff_sqrt_sq_add_sq hδ
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hFd : Differentiable ℝ (correctedDrift b ε) :=
    (contDiff_correctedDrift hb ε).differentiable (by simp)
  have hwd : Differentiable ℝ fun y => Real.sqrt (u y ^ 2 + δ ^ 2) :=
    (hΦ.comp hu).differentiable (by simp)
  -- the chain rules `∇(Φ_δ ∘ u) = Φ_δ'(u) ∇u` and `Δ(Φ_δ ∘ u) = Φ_δ'(u) Δu + Φ_δ''(u) |∇u|²`
  have hgrad : ∇ (fun y => Real.sqrt (u y ^ 2 + δ ^ 2)) x =
      (u x / Real.sqrt (u x ^ 2 + δ ^ 2)) • ∇ u x := by
    have h := gradient_comp (Φ := fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2))
      ((hΦ.differentiable (by simp)) (u x)) (hud x)
    rwa [deriv_sqrt_sq_add_sq hδ] at h
  have hlap : Δ (fun y => Real.sqrt (u y ^ 2 + δ ^ 2)) x =
      u x / Real.sqrt (u x ^ 2 + δ ^ 2) * Δ u x
        + δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 * ‖∇ u x‖ ^ 2 := by
    have h := laplacian_comp (Φ := fun s : ℝ => Real.sqrt (s ^ 2 + δ ^ 2))
      (hΦ.of_le (by simp)) (hu.of_le (by simp)) x
    rwa [deriv_deriv_sqrt_sq_add_sq hδ, deriv_sqrt_sq_add_sq hδ] at h
  -- the product rule `∇·(w F) = F·∇w + w ∇·F`, for `w = Φ_δ ∘ u` and for `w = u`
  rw [stationaryCorrectedOperator, stationaryCorrectedOperator, divergence_smul (hwd x) (hFd x),
    divergence_smul (hud x) (hFd x), hgrad, hlap, real_inner_smul_right]
  field_simp
  linear_combination Real.sqrt (u x ^ 2 + δ ^ 2) ^ 2 * divergence (correctedDrift b ε) x *
    sq_sqrt_sq_add_sq hδ (u x)

/-- **Kato's identity** (a step toward Kato's bound in the Kato–Hopf route). For smooth
periodic `b`, every real `ε`, a smooth periodic solution `u` of `eq:stationary-approx`
(`main-ndim-projection.tex`, l.228–231) and `δ > 0`, the integral over `𝕋ⁿ` of the identity
`stationaryCorrectedOperator_sqrt_sq_add_sq` gives
`ε ∫_{𝕋ⁿ} δ²|∇u|²/(u² + δ²)^{3/2} = ∫_{𝕋ⁿ} (δ²/√(u² + δ²)) ∇·F`, where `F = b − ε (D_x b) b`:
`𝓛(Φ_δ ∘ u)` is the divergence of a periodic flux, so its integral vanishes, and `𝓛u = 0`. -/
theorem mul_integral_kato_eq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (ε : ℝ) {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u)
    (heq : ∀ x, stationaryCorrectedOperator b ε u x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ε * ∫ x, δ ^ 2 * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 ∂torusVolume =
      ∫ x, δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) * divergence (correctedDrift b ε) x
        ∂torusVolume := by
  have hw : ContDiff ℝ ∞ fun y => Real.sqrt (u y ^ 2 + δ ^ 2) :=
    (contDiff_sqrt_sq_add_sq hδ).comp hu
  have hw_per : IsPeriodic fun y => Real.sqrt (u y ^ 2 + δ ^ 2) := fun z x => by
    simp only [hu_per z x]
  have hA : Integrable (fun x => δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) *
      divergence (correctedDrift b ε) x) torusVolume :=
    integrable_torus_of_continuous ((continuous_const.div hw.continuous fun x =>
      (sqrt_sq_add_sq_pos hδ (u x)).ne').mul
        (continuous_divergence ((contDiff_correctedDrift hb ε).of_le (by simp))))
  have hB : Integrable (fun x => δ ^ 2 * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3)
      torusVolume :=
    integrable_torus_of_continuous ((continuous_const.mul
      ((continuous_gradient (hu.of_le (by simp))).norm.pow 2)).div (hw.continuous.pow 3)
        fun x => (pow_pos (sqrt_sq_add_sq_pos hδ (u x)) 3).ne')
  have hpt : ∀ x, stationaryCorrectedOperator b ε (fun y => Real.sqrt (u y ^ 2 + δ ^ 2)) x =
      δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) * divergence (correctedDrift b ε) x
        - ε * (δ ^ 2 * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3) := by
    intro x
    rw [stationaryCorrectedOperator_sqrt_sq_add_sq hb ε hu hδ x, heq x, mul_zero, zero_add]
  have h0 := integral_stationaryCorrectedOperator_eq_zero hb hb_per ε hw hw_per
  rw [integral_congr_ae (ae_of_all _ hpt), integral_sub hA (hB.const_mul ε),
    integral_const_mul] at h0
  linarith

/-- **Kato's bound** (the first step of the Kato–Hopf route). For smooth
periodic `b` and `ε > 0` there is a constant `C ≥ 0`, depending only on `b` and `ε`, such that
every smooth periodic solution `u` of `eq:stationary-approx` (`main-ndim-projection.tex`,
l.228–231) satisfies `∫_{𝕋ⁿ} δ|∇u|²/(u² + δ²)^{3/2} ≤ C` for every `δ > 0`. The proof takes
`C = K/ε` for a bound `K` of `|∇·F|` on `𝕋ⁿ`, such as `‖∇·F‖_∞`, where `F = b − ε (D_x b) b`: by
Kato's identity `mul_integral_kato_eq`, the integral is `(εδ)⁻¹ ∫_{𝕋ⁿ} (δ²/√(u² + δ²)) ∇·F`, with
`0 ≤ δ²/√(u² + δ²) ≤ δ` and `|𝕋ⁿ| = 1`. -/
theorem exists_integral_kato_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec n → ℝ, ContDiff ℝ ∞ u → IsPeriodic u →
      (∀ x, stationaryCorrectedOperator b ε u x = 0) → ∀ δ : ℝ, 0 < δ →
        ∫ x, δ * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 ∂torusVolume ≤ C := by
  obtain ⟨K, hK⟩ := (isPeriodic_divergence (isPeriodic_correctedDrift hb_per ε)).exists_norm_le
    (continuous_divergence ((contDiff_correctedDrift hb ε).of_le (by simp)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K / ε, div_nonneg hK0 hε.le, fun u hu hu_per heq δ hδ => ?_⟩
  -- `|(δ²/√(u² + δ²)) ∇·F| ≤ δ K`
  have hbound : ∀ x, ‖δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) * divergence (correctedDrift b ε) x‖ ≤
      δ * K := by
    intro x
    have h0 : 0 ≤ δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) :=
      div_nonneg (sq_nonneg δ) (sqrt_sq_add_sq_pos hδ (u x)).le
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_mul (div_sqrt_sq_add_sq_le hδ (u x)) (hK x) (norm_nonneg _) hδ.le
  have hJ := norm_integral_le_of_norm_le_const (μ := torusVolume) (ae_of_all _ hbound)
  have hvol : (torusVolume : Measure (Vec n)).real univ = 1 := by
    simp [Measure.real, volume_unitCube]
  rw [hvol, mul_one] at hJ
  -- Kato's identity: `∫ δ|∇u|²/(u² + δ²)^{3/2} = (εδ)⁻¹ ∫ (δ²/√(u² + δ²)) ∇·F`
  have hI : ∫ x, δ * ‖∇ u x‖ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) ^ 3 ∂torusVolume =
      (ε * δ)⁻¹ * ∫ x, δ ^ 2 / Real.sqrt (u x ^ 2 + δ ^ 2) * divergence (correctedDrift b ε) x
        ∂torusVolume := by
    rw [← mul_integral_kato_eq hb hb_per ε hu hu_per heq hδ, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    field_simp
  rw [hI]
  calc _ ≤ (ε * δ)⁻¹ * (δ * K) :=
        mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans hJ) (by positivity)
    _ = K / ε := by
        field_simp

end StationaryKFP
