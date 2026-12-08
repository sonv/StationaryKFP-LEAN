/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Kinetic.FluxDefect
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Group.Integral
import StationaryKFP.Approximation.CenteredIsometry
import StationaryKFP.Approximation.CorrectorMoments
import StationaryKFP.Approximation.ProfileEquation
import StationaryKFP.Approximation.Projection
import StationaryKFP.Approximation.ProjectionSplit
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.Moments
import StationaryKFP.Kinetic.FluxDefectMoment
import StationaryKFP.Kinetic.MacroEquation
import StationaryKFP.Kinetic.ProfileSmoothness
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Kinetic.SMClosure
import StationaryKFP.Kinetic.VelocityPolynomialSM

/-!
# The identities of the stationary kinetic density

This module formalizes `lem:stationary-identities` of `main-ndim-projection.tex`
(commit `1f1676f`; statement l.3599–3623, proof l.3625–3649) with its three steps, and the
microscopic identity `thm:intro-structure#micro-identity` (l.3666 and l.3677–3683). Here `ρ` is a
density on `𝕋ⁿ × ℝⁿ` with centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` (`centeredProfile`,
`eq:approx-1`) and marginal `m = ∫ ρ dv` (`marginal`), `u` is the normalized smooth solution of
`eq:stationary-approx`, `f = u + ε g[u]` is the first-order profile (`firstOrderProfile`,
l.1380–1386), and the error `h = φ − f` (l.1548–1551) is a variable with its defining equation
`hh`, with `q = Π h` and `r = (I − Π) h`:

- `stationary_splitting` (graph node `lem:stationary-identities#splitting`,
  `eq:stationary-splitting`, l.3602–3609, proof l.3626–3633): `φ = u + ε g[u] + q + r` with
  `Π g[u] = Π r = 0`; `Π φ = m = u + q`; `g[u] = g[m] − g[q]`, since the corrector is linear in
  `(a, ∇ₓa)`; `(I − Π) φ = ε g[m] + (r − ε g[q])`; and `Π g[q] = 0`, so `Π (r − ε g[q]) = 0`. It
  uses `Π f = u` (`maxwellianProjection_firstOrderProfile`), `Π g[a] = 0`
  (`maxwellianProjection_kineticCorrector`), `Π r = 0`
  (`maxwellianProjection_sub_maxwellianProjection`), `Π φ = m`
  (`maxwellianProjection_centeredProfile`) and the linearity of `Π` on `𝒮_M` (`Kinetic/SMBridges`).
- `flux_eq_add_fluxDefect` (graph node `lem:stationary-identities#flux`,
  `eq:stationary-flux-identity`, l.3610–3615, proof l.3635–3644):
  `∫ v ρ dv = ∫ (b + y) φ M dy = b m − ε (∇ₓu + c u) + ∫ y r M dy = F m − ε ∇ₓm + 𝒟_ε`, by the
  translation `v = b(x) + y`, the flux of the first-order profile
  (`integral_maxwellian_mul_firstOrderProfile_smul`) and `∫ y r M dy = ∫ y h M dy`
  (`integral_sub_maxwellianProjection_mul_maxwellian_smul`).
- `stationary_moment_identity` (graph node `lem:stationary-identities#second-moment`,
  `eq:stationary-moment-identity`, l.3616–3622, proof l.3646–3648), entrywise:
  `∫ (v − b)ᵢ(v − b)ⱼ ρ dv = ∫ yᵢyⱼ φ M dy = m δᵢⱼ − ε m Sᵢⱼ + ∫ yᵢyⱼ (r − ε g[q]) M dy`, and the
  last integral is `∫ (yᵢyⱼ − δᵢⱼ)(r − ε g[q]) M dy`, by the same translation, `∫ yᵢyⱼ M = δᵢⱼ`
  (`integral_coord_mul_coord_mul_maxwellian`), `∫ yᵢyⱼ M g[m] = −m Sᵢⱼ`
  (`integral_coord_mul_coord_mul_maxwellian_mul_kineticCorrector`) and
  `Π (r − ε g[q]) = 0`.
- `stationary_identities` (graph node `lem:stationary-identities`): the three steps assembled.
- `weightedL2Norm_sub_localMaxwellian_mul_marginal` (graph node
  `thm:intro-structure#micro-identity`): `(I − Π) φ = ε g[u] + r`, and
  `‖ρ − M_b m‖_{L²(M_b⁻¹)} = ‖φ − m‖_𝓗 = ‖ε g[u] + r‖_𝓗`, by the splitting and the centered
  isometry (`weightedL2Norm_sub_localMaxwellian_mul`) with `a = m`.

All five targets hold for every real `ε`; the source fixes `ε > 0`. The density `ρ` enters through
the premise `hφ : MemSM (centeredProfile b ρ)`, the explicit premise of ruling R1, in place of
`lem:stationary-kinetic-smoothness`. With `memSM_firstOrderProfile` and `memSM_kineticCorrector` it
puts `h`, `r`, `g[q]`, `g[m]` and `r − ε g[q]` in `𝒮_M`, which gives the integrability of every
velocity fiber used here (the fiber lemmas of `Kinetic/SMBridges`). The first four targets use
neither the kinetic equation nor the mass of `ρ`, so they hold for every `ρ` whose centered profile
lies in `𝒮_M`. The last target uses the frozen class `IsKineticStationaryDensity` (`Defs`) only for
the measurability of `ρ` (`hρ.1`). Nothing here assumes the Hairer–Pavliotis results or the
uniqueness of `ρ`. The solution `u` enters only through its hypothesis `hu`: its smoothness and
periodicity come from the frozen solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and
`hu.2.1`), and its equation, normalization and positivity are not used. Nothing here assumes the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the existence or
uniqueness of the solution. No target carries the Lean weight premise of `lem:resolvent` (i).
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Private helpers -/

/-- The corrector `g[a] = −y·(Da + c a) − ½ a (y⊗y − Id) : S` is additive in the pair `(a, Da)`:
`g[a₁ + a₂] = g[a₁] + g[a₂]`. -/
private theorem kineticCorrector_fun_add (b : Vec n → Vec n) (a₁ a₂ : Vec n → ℝ)
    (D₁ D₂ : Vec n → Vec n) (p : Vec n × Vec n) :
    kineticCorrector b (fun x => a₁ x + a₂ x) (fun x => D₁ x + D₂ x) p =
      kineticCorrector b a₁ D₁ p + kineticCorrector b a₂ D₂ p := by
  show -⟪p.2, D₁ p.1 + D₂ p.1 + (a₁ p.1 + a₂ p.1) • acceleration b p.1⟫
      - (1 / 2) * (a₁ p.1 + a₂ p.1) * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j =
    (-⟪p.2, D₁ p.1 + a₁ p.1 • acceleration b p.1⟫
      - (1 / 2) * a₁ p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j)
    + (-⟪p.2, D₂ p.1 + a₂ p.1 • acceleration b p.1⟫
      - (1 / 2) * a₂ p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j)
  have e : D₁ p.1 + D₂ p.1 + (a₁ p.1 + a₂ p.1) • acceleration b p.1 =
      (D₁ p.1 + a₁ p.1 • acceleration b p.1) + (D₂ p.1 + a₂ p.1 • acceleration b p.1) := by
    module
  rw [e, inner_add_right]
  ring

/-- `y ↦ yᵢ yⱼ F(x, y) M(y)` is integrable for `F ∈ 𝒮_M`. -/
private theorem integrable_coord_mul_coord_mul_fiber {F : Vec n × Vec n → ℝ} (hF : MemSM F)
    (i j : Fin n) (x : Vec n) : Integrable fun y => y i * y j * F (x, y) * maxwellian y := by
  have e : (fun y => y i * y j * F (x, y) * maxwellian y) =
      fun y => y i * (y j * F (x, y)) * maxwellian y := by
    funext y
    ring
  rw [e]
  exact integrable_coord_mul_fiber (hF.coord_mul j) i x

/-- For `F ∈ 𝒮_M`, `y ↦ (M(y) F(x, y)) (w + y)` is integrable, with integral
`Π F(x) w + ∫ F(x, y) M(y) y dy`. -/
private theorem maxwellian_mul_smul_add_fiber {F : Vec n × Vec n → ℝ} (hF : MemSM F)
    (w x : Vec n) :
    Integrable (fun y => (maxwellian y * F (x, y)) • (w + y)) ∧
      ∫ y, (maxwellian y * F (x, y)) • (w + y) =
        maxwellianProjection F x • w + ∫ y, (F (x, y) * maxwellian y) • y := by
  have e : (fun y => (maxwellian y * F (x, y)) • (w + y)) =
      fun y => (F (x, y) * maxwellian y) • w + (F (x, y) * maxwellian y) • y := by
    funext y
    rw [mul_comm, smul_add]
  have h1 : Integrable fun y => (F (x, y) * maxwellian y) • w :=
    (integrable_fiber_mul_maxwellian hF x).smul_const w
  have h2 : Integrable fun y => (F (x, y) * maxwellian y) • y :=
    integrable_fiber_mul_maxwellian_smul hF x
  have eP : maxwellianProjection F x = ∫ y, F (x, y) * maxwellian y := rfl
  rw [e, eP]
  exact ⟨h1.add h2, by rw [integral_add h1 h2, integral_smul_const]⟩

/-- The facts behind the identities: `h ∈ 𝒮_M`; `q = Π h` is smooth and periodic;
`h = φ − (u + ε g[u])`; `m = u + q`, which is smooth and periodic; `∇ₓm = ∇ₓu + ∇ₓq`; and
`g[m] = g[u] + g[q]`. -/
private theorem stationary_core {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hφ : MemSM (centeredProfile b ρ))
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) :
    MemSM h ∧ ContDiff ℝ ∞ (maxwellianProjection h) ∧ IsPeriodic (maxwellianProjection h) ∧
      (∀ p, h p = centeredProfile b ρ p - (u p.1 + ε * kineticCorrector b u (∇ u) p)) ∧
      (∀ x, marginal ρ x = u x + maxwellianProjection h x) ∧
      ContDiff ℝ ∞ (marginal ρ) ∧ IsPeriodic (marginal ρ) ∧
      (∀ x, ∇ (marginal ρ) x = ∇ u x + ∇ (maxwellianProjection h) x) ∧
      ∀ p, kineticCorrector b (marginal ρ) (∇ (marginal ρ)) p =
        kineticCorrector b u (∇ u) p
          + kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p := by
  have hf : MemSM (firstOrderProfile b ε u) := memSM_firstOrderProfile hb hb_per hu.1 hu.2.1 ε
  have hhSM : MemSM h := by
    rw [hh]
    exact hφ.sub hf
  have hq : ContDiff ℝ ∞ (maxwellianProjection h) := hhSM.contDiff_maxwellianProjection
  have hq_per : IsPeriodic (maxwellianProjection h) := hhSM.2.1.isPeriodic_maxwellianProjection
  have hhp : ∀ p, h p = centeredProfile b ρ p - (u p.1 + ε * kineticCorrector b u (∇ u) p) := by
    subst hh
    exact fun p => rfl
  have hmx : ∀ x, marginal ρ x = u x + maxwellianProjection h x := by
    intro x
    rw [hh, MemSM.maxwellianProjection_sub hφ hf x, maxwellianProjection_centeredProfile,
      maxwellianProjection_firstOrderProfile]
    ring
  have hm : marginal ρ = fun x => u x + maxwellianProjection h x := funext hmx
  have hm_smooth : ContDiff ℝ ∞ (marginal ρ) := by
    rw [hm]
    exact hu.1.add hq
  have hm_per : IsPeriodic (marginal ρ) := fun z x => by
    rw [hmx, hmx, hu.2.1 z x, hq_per z x]
  have hgrad : ∀ x, ∇ (marginal ρ) x = ∇ u x + ∇ (maxwellianProjection h) x := by
    intro x
    -- `∇ = (toDual)⁻¹ ∘ D` is additive on functions differentiable at `x`
    rw [hm]
    show _ = (InnerProductSpace.toDual ℝ (Vec n)).symm (fderiv ℝ u x)
      + (InnerProductSpace.toDual ℝ (Vec n)).symm (fderiv ℝ (maxwellianProjection h) x)
    rw [← map_add]
    exact (hasFDerivAt_iff_hasGradientAt.1 (((hu.1.differentiable (by simp)) x).hasFDerivAt.add
      ((hq.differentiable (by simp)) x).hasFDerivAt)).gradient
  refine ⟨hhSM, hq, hq_per, hhp, hmx, hm_smooth, hm_per, hgrad, fun p => ?_⟩
  rw [show ∇ (marginal ρ) = fun x => ∇ u x + ∇ (maxwellianProjection h) x from funext hgrad, hm]
  exact kineticCorrector_fun_add b u _ (∇ u) _ p

/-! ## The identities of the stationary kinetic density -/

/-- **The splitting of `φ_∞^ε`** (graph node `lem:stationary-identities#splitting`,
`eq:stationary-splitting`, l.3602–3609, proof l.3626–3633): for every `ρ` whose centered profile
`φ` lies in `𝒮_M` (R1; in particular a normalized smooth solution of `eq:stationary-kfp`, whose
equation the identity does not use), with marginal `m`, the normalized smooth solution `u` of
`eq:stationary-approx`, and the error `h = φ − (u + ε g[u])` with `q = Π h` and `r = (I − Π) h`:
`φ = u + ε g[u] + q + r` with `Π g[u] = Π r = 0`; `Π φ = m = u + q`; `g[u] = g[m] − g[q]`;
`(I − Π) φ = ε g[m] + (r − ε g[q])`; and `Π g[q] = 0`, so `Π (r − ε g[q]) = 0`. Every real `ε`. -/
theorem stationary_splitting {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hφ : MemSM (centeredProfile b ρ)) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) :
    (∀ p, centeredProfile b ρ p =
        u p.1 + ε * kineticCorrector b u (∇ u) p + maxwellianProjection h p.1
          + (h p - maxwellianProjection h p.1)) ∧
      (∀ x, maxwellianProjection (kineticCorrector b u (∇ u)) x = 0 ∧
        maxwellianProjection (fun p => h p - maxwellianProjection h p.1) x = 0) ∧
      (∀ x, maxwellianProjection (centeredProfile b ρ) x = marginal ρ x ∧
        marginal ρ x = u x + maxwellianProjection h x) ∧
      (∀ p, kineticCorrector b u (∇ u) p =
        kineticCorrector b (marginal ρ) (∇ (marginal ρ)) p
          - kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p) ∧
      (∀ p, centeredProfile b ρ p - maxwellianProjection (centeredProfile b ρ) p.1 =
        ε * kineticCorrector b (marginal ρ) (∇ (marginal ρ)) p
          + (h p - maxwellianProjection h p.1
            - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p)) ∧
      ∀ x, maxwellianProjection
          (kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h))) x = 0 ∧
        maxwellianProjection (fun p => h p - maxwellianProjection h p.1
          - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p) x =
          0 := by
  obtain ⟨hhSM, hq, hq_per, hhp, hmx, -, -, -, hgm⟩ := stationary_core hb hb_per hφ hu hh
  have hgq : MemSM (kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h))) :=
    memSM_kineticCorrector hb hb_per hq hq_per
  refine ⟨fun p => ?_, fun x => ⟨maxwellianProjection_kineticCorrector b u (∇ u) x,
    maxwellianProjection_sub_maxwellianProjection h x⟩,
    fun x => ⟨maxwellianProjection_centeredProfile b ρ x, hmx x⟩, fun p => ?_, fun p => ?_,
    fun x => ⟨maxwellianProjection_kineticCorrector b _ _ x, ?_⟩⟩
  · rw [hhp p]
    ring
  · rw [hgm p]
    ring
  · rw [maxwellianProjection_centeredProfile, hgm p, hhp p, hmx p.1]
    ring
  · rw [MemSM.maxwellianProjection_sub hhSM.sub_maxwellianProjection_fst (hgq.const_mul ε) x,
      maxwellianProjection_sub_maxwellianProjection, maxwellianProjection_const_mul,
      maxwellianProjection_kineticCorrector, mul_zero, sub_zero]

/-- **The flux identity** (graph node `lem:stationary-identities#flux`,
`eq:stationary-flux-identity`, l.3610–3615, proof l.3635–3644): with `ρ`, `u`, `h`, `q`, `r` as
in `stationary_splitting`, at every `x`,
`∫ v ρ dv = ∫ (b + y) φ M dy = b m − ε (∇ₓu + c u) + ∫ y r M dy = F m − ε ∇ₓm + 𝒟_ε`, where
`F = b − εc` and `𝒟_ε` is the flux defect of `h`. Every real `ε`. -/
theorem flux_eq_add_fluxDefect {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hφ : MemSM (centeredProfile b ρ)) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) (x : Vec n) :
    flux ρ x = ∫ y, (maxwellian y * centeredProfile b ρ (x, y)) • (b x + y) ∧
      ∫ y, (maxwellian y * centeredProfile b ρ (x, y)) • (b x + y) =
        marginal ρ x • b x - ε • (∇ u x + u x • acceleration b x)
          + ∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y ∧
      marginal ρ x • b x - ε • (∇ u x + u x • acceleration b x)
          + ∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y =
        marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x + fluxDefect b ε h x := by
  obtain ⟨hhSM, -, -, -, hmx, -, -, hgrad, -⟩ := stationary_core hb hb_per hφ hu hh
  have hf : MemSM (firstOrderProfile b ε u) := memSM_firstOrderProfile hb hb_per hu.1 hu.2.1 ε
  have hhf : ∀ p, h p = centeredProfile b ρ p - firstOrderProfile b ε u p := by
    subst hh
    exact fun p => rfl
  obtain ⟨if1, -⟩ := maxwellian_mul_smul_add_fiber hf (b x) x
  obtain ⟨ih1, ih2⟩ := maxwellian_mul_smul_add_fiber hhSM (b x) x
  refine ⟨?_, ?_, ?_⟩
  · show ∫ v, ρ (x, v) • v = _
    rw [← integral_add_left_eq_self (μ := volume) (fun v => ρ (x, v) • v) (b x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ρ (x, b x + y) • (b x + y) =
      (maxwellian y * (ρ (x, b x + y) / maxwellian y)) • (b x + y)
    rw [mul_div_cancel₀ _ (maxwellian_pos y).ne']
  · have e : (fun y => (maxwellian y * centeredProfile b ρ (x, y)) • (b x + y)) = fun y =>
        (maxwellian y * firstOrderProfile b ε u (x, y)) • (b x + y)
          + (maxwellian y * h (x, y)) • (b x + y) := by
      funext y
      rw [← add_smul, ← mul_add, hhf (x, y)]
      congr 1
      ring
    rw [e, integral_add if1 ih1, integral_maxwellian_mul_firstOrderProfile_smul, ih2,
      integral_sub_maxwellianProjection_mul_maxwellian_smul, hmx x]
    show u x • (b x - ε • acceleration b x) - ε • ∇ u x + _ = _
    module
  · rw [hgrad x, hmx x]
    show _ = (u x + maxwellianProjection h x) • (b x - ε • acceleration b x)
      - ε • (∇ u x + ∇ (maxwellianProjection h) x)
      + ((∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y)
        + ε • (∇ (maxwellianProjection h) x + maxwellianProjection h x • acceleration b x))
    module

/-- **The second-moment identity** (graph node `lem:stationary-identities#second-moment`,
`eq:stationary-moment-identity`, l.3616–3622, proof l.3646–3648): with `ρ`, `u`, `h`, `q`, `r` as
in `stationary_splitting`, at every `x` and for all `i, j`,
`∫ (v − b)ᵢ(v − b)ⱼ ρ dv = ∫ yᵢyⱼ φ M dy = m δᵢⱼ − ε m Sᵢⱼ + ∫ yᵢyⱼ (r − ε g[q]) M dy`, and the
last integral is `∫ (yᵢyⱼ − δᵢⱼ)(r − ε g[q]) M dy`; so
`∫ (v − b)⊗(v − b) ρ dv = m (Id − ε S) + ∫ (y⊗y − Id)(r − ε g[q]) M dy`. Every real `ε`. -/
theorem stationary_moment_identity {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hφ : MemSM (centeredProfile b ρ))
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) (x : Vec n)
    (i j : Fin n) :
    ∫ v, (v i - b x i) * (v j - b x j) * ρ (x, v) =
        ∫ y, y i * y j * centeredProfile b ρ (x, y) * maxwellian y ∧
      ∫ y, y i * y j * centeredProfile b ρ (x, y) * maxwellian y =
        marginal ρ x * (if i = j then 1 else 0) - ε * (marginal ρ x * strainRate b x i j)
          + ∫ y, y i * y j * (h (x, y) - maxwellianProjection h x
              - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h))
                (x, y)) * maxwellian y ∧
      ∫ y, y i * y j * (h (x, y) - maxwellianProjection h x
          - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
          * maxwellian y =
        ∫ y, hermiteQuadratic y i j * (h (x, y) - maxwellianProjection h x
          - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
          * maxwellian y := by
  obtain ⟨hhSM, hq, hq_per, hhp, hmx, hm_smooth, hm_per, -, hgm⟩ :=
    stationary_core hb hb_per hφ hu hh
  have hgq : MemSM (kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h))) :=
    memSM_kineticCorrector hb hb_per hq hq_per
  have hgm' : MemSM (kineticCorrector b (marginal ρ) (∇ (marginal ρ))) :=
    memSM_kineticCorrector hb hb_per hm_smooth hm_per
  have hX : MemSM (fun p => h p - maxwellianProjection h p.1
      - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p) :=
    hhSM.sub_maxwellianProjection_fst.sub (hgq.const_mul ε)
  have I3 : Integrable fun y => y i * y j * (h (x, y) - maxwellianProjection h x
      - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
      * maxwellian y :=
    integrable_coord_mul_coord_mul_fiber hX i j x
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_add_left_eq_self (μ := volume)
      (fun v : Vec n => (v i - b x i) * (v j - b x j) * ρ (x, v)) (b x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ((b x + y) i - b x i) * ((b x + y) j - b x j) * ρ (x, b x + y) =
      y i * y j * (ρ (x, b x + y) / maxwellian y) * maxwellian y
    rw [PiLp.add_apply, PiLp.add_apply, add_sub_cancel_left, add_sub_cancel_left,
      mul_assoc (y i * y j) _ (maxwellian y), div_mul_cancel₀ _ (maxwellian_pos y).ne']
  · have I1 : Integrable fun y => y i * y j * marginal ρ x * maxwellian y :=
      integrable_coord_mul_coord_mul_fiber (memSM_fun_fst hm_smooth hm_per) i j x
    have I2 : Integrable fun y => y i * y j
        * (ε * kineticCorrector b (marginal ρ) (∇ (marginal ρ)) (x, y)) * maxwellian y :=
      integrable_coord_mul_coord_mul_fiber (hgm'.const_mul ε) i j x
    have e : (fun y => y i * y j * centeredProfile b ρ (x, y) * maxwellian y) = fun y =>
        y i * y j * marginal ρ x * maxwellian y
          + y i * y j * (ε * kineticCorrector b (marginal ρ) (∇ (marginal ρ)) (x, y))
            * maxwellian y
          + y i * y j * (h (x, y) - maxwellianProjection h x
              - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h))
                (x, y)) * maxwellian y := by
      funext y
      have hxy : h (x, y) = centeredProfile b ρ (x, y)
          - (u x + ε * kineticCorrector b u (∇ u) (x, y)) := hhp (x, y)
      rw [hxy, hgm (x, y), hmx x]
      ring
    have e1 : ∫ y, y i * y j * marginal ρ x * maxwellian y =
        marginal ρ x * (if i = j then 1 else 0) := by
      rw [← integral_coord_mul_coord_mul_maxwellian i j, ← integral_const_mul]
      congr 1
      funext y
      ring
    have e2 : ∫ y, y i * y j * (ε * kineticCorrector b (marginal ρ) (∇ (marginal ρ)) (x, y))
        * maxwellian y = ε * -(marginal ρ x * strainRate b x i j) := by
      rw [← integral_coord_mul_coord_mul_maxwellian_mul_kineticCorrector b (marginal ρ)
        (∇ (marginal ρ)) x i j, ← integral_const_mul]
      congr 1
      funext y
      ring
    have I12 : Integrable fun y => y i * y j * marginal ρ x * maxwellian y
        + y i * y j * (ε * kineticCorrector b (marginal ρ) (∇ (marginal ρ)) (x, y))
          * maxwellian y :=
      I1.add I2
    rw [e, integral_add I12 I3, integral_add I1 I2, e1, e2]
    ring
  · have I4 : Integrable fun y => (h (x, y) - maxwellianProjection h x
        - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
        * maxwellian y :=
      integrable_fiber_mul_maxwellian hX x
    have h0 : ∫ y, (h (x, y) - maxwellianProjection h x
        - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
        * maxwellian y = 0 :=
      ((stationary_splitting hb hb_per hφ hu hh).2.2.2.2.2 x).2
    have e : (fun y => hermiteQuadratic y i j * (h (x, y) - maxwellianProjection h x
        - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
        * maxwellian y) = fun y => y i * y j * (h (x, y) - maxwellianProjection h x
          - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
          * maxwellian y
        - (if i = j then 1 else 0) * ((h (x, y) - maxwellianProjection h x
          - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) (x, y))
          * maxwellian y) := by
      funext y
      show (y i * y j - if i = j then 1 else 0) * _ * _ = _
      ring
    rw [e, integral_sub I3 (I4.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]

/-- **The projection, flux and second-moment identities** (graph node
`lem:stationary-identities`, l.3599–3623, proof l.3625–3649): with `ρ`, `u`, `h`, `q`, `r` as in
`stationary_splitting` and `𝒟_ε` the flux defect of `h`, `Π φ = m = u + q` and
`(I − Π) φ = ε g[m] + (r − ε g[q])` (`eq:stationary-splitting`), `Π (r − ε g[q]) = 0`,
`∫ v ρ dv = F m − ε ∇ₓm + 𝒟_ε` (`eq:stationary-flux-identity`), and
`∫ (v − b)⊗(v − b) ρ dv = m (Id − ε S) + ∫ (y⊗y − Id)(r − ε g[q]) M dy`
(`eq:stationary-moment-identity`). Every real `ε`. -/
theorem stationary_identities {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hφ : MemSM (centeredProfile b ρ)) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) :
    (∀ x, maxwellianProjection (centeredProfile b ρ) x = marginal ρ x ∧
        marginal ρ x = u x + maxwellianProjection h x) ∧
      (∀ p, centeredProfile b ρ p - maxwellianProjection (centeredProfile b ρ) p.1 =
        ε * kineticCorrector b (marginal ρ) (∇ (marginal ρ)) p
          + (h p - maxwellianProjection h p.1
            - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p)) ∧
      (∀ x, maxwellianProjection (fun p => h p - maxwellianProjection h p.1
          - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h)) p) x =
          0) ∧
      (∀ x, flux ρ x =
        marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x + fluxDefect b ε h x) ∧
      ∀ (x : Vec n) (i j : Fin n), ∫ v, (v i - b x i) * (v j - b x j) * ρ (x, v) =
        marginal ρ x * ((if i = j then 1 else 0) - ε * strainRate b x i j)
          + ∫ y, hermiteQuadratic y i j * (h (x, y) - maxwellianProjection h x
              - ε * kineticCorrector b (maxwellianProjection h) (∇ (maxwellianProjection h))
                (x, y)) * maxwellian y := by
  obtain ⟨-, -, hs3, -, hs5, hs6⟩ := stationary_splitting hb hb_per hφ hu hh
  refine ⟨hs3, hs5, fun x => (hs6 x).2, fun x => ?_, fun x i j => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := flux_eq_add_fluxDefect hb hb_per hφ hu hh x
    exact e1.trans (e2.trans e3)
  · obtain ⟨e1, e2, e3⟩ := stationary_moment_identity hb hb_per hφ hu hh x i j
    rw [e1, e2, e3]
    ring

/-- **The microscopic part of `ρ_∞^ε` in `𝓗`** (graph node `thm:intro-structure#micro-identity`,
l.3666 and l.3677–3683): for a normalized smooth solution `ρ` of `eq:stationary-kfp` whose
centered profile `φ` lies in `𝒮_M` (R1), with marginal `m`, and `u`, `h`, `r` as in
`stationary_splitting`, `(I − Π) φ = ε g[u] + r`, and
`‖ρ − M_b m‖_{L²(M_b⁻¹)} = ‖φ − m‖_𝓗 = ‖ε g[u] + r‖_𝓗`. Every real `ε`. -/
theorem weightedL2Norm_sub_localMaxwellian_mul_marginal {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} {ρ : Vec n × Vec n → ℝ}
    (hρ : IsKineticStationaryDensity b ε ρ) (hφ : MemSM (centeredProfile b ρ)) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) :
    (∀ p, centeredProfile b ρ p - maxwellianProjection (centeredProfile b ρ) p.1 =
        ε * kineticCorrector b u (∇ u) p + (h p - maxwellianProjection h p.1)) ∧
      weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) =
        eLpNorm (fun p => centeredProfile b ρ p - marginal ρ p.1) 2 gaussianPhaseMeasure ∧
      eLpNorm (fun p => centeredProfile b ρ p - marginal ρ p.1) 2 gaussianPhaseMeasure =
        eLpNorm (fun p => ε * kineticCorrector b u (∇ u) p + (h p - maxwellianProjection h p.1))
          2 gaussianPhaseMeasure := by
  obtain ⟨hs1, -, hs3, -⟩ := stationary_splitting hb hb_per hφ hu hh
  obtain ⟨-, -, -, -, -, hm_smooth, -⟩ := stationary_core hb hb_per hφ hu hh
  have hI : ∀ p, centeredProfile b ρ p - maxwellianProjection (centeredProfile b ρ) p.1 =
      ε * kineticCorrector b u (∇ u) p + (h p - maxwellianProjection h p.1) := by
    intro p
    rw [(hs3 p.1).1, (hs3 p.1).2]
    linear_combination hs1 p
  refine ⟨hI, weightedL2Norm_sub_localMaxwellian_mul hb.continuous.measurable
    hρ.1.continuous.measurable hm_smooth.continuous.measurable, ?_⟩
  congr 1
  funext p
  rw [← (hs3 p.1).1]
  exact hI p

end StationaryKFP
