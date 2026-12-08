/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.DriftTestFunctions
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The stationary equation tested against `Φ'(u)`

The computation that Steps 1 to 4 of the proof of `thm:stationary-bounds` start from
(`main-ndim-projection.tex`, commit `1f1676f`, l.1667–1678, and the tests at l.1704, 1739, 1791
and 1896). Each of these steps tests `eq:stationary-u`, `b·∇ₓu = ε G u`
with `G u = ∇ₓ·(∇ₓu + c u)` and `c = (D_x b) b`, against a function of the form `Φ'(u)`: against
`u⁻¹` (`Φ = log`; Step 1, graph node `thm:stationary-bounds#log-H1`, l.1704), against `log u`
(`Φ(s) = s log s − s`; Step 2, `thm:stationary-bounds#entropy-seed`, l.1739), against `u^{p−1}`
(`Φ(s) = sᵖ/p`; Step 3, `eq:positive-power-energy`, l.1791) and against `u^{−p−1}`
(`Φ(s) = −s^{−p}/p`; Step 4, `eq:negative-power-energy`, l.1896). The computation has no graph
node of its own: it is the step that these four nodes share, and it consumes the drift
cancellation `eq:drift-cancellation` (l.1668–1676). This module proves:
* `integral_mul_divergence_eq_neg_integral_inner_gradient`: the integration by parts
  `∫_{𝕋ⁿ} φ ∇ₓ·F dx = −∫_{𝕋ⁿ} F·∇ₓφ dx` for every `C¹` periodic function `φ` and every `C¹`
  periodic vector field `F`, not only for those built from the solution;
* `IsCorrectedStationaryDensity.integral_deriv_mul_diffusionOperator_eq_zero`: for smooth periodic
  `b` with `∇ₓ·b = 0`, a normalized smooth solution `u` of `eq:stationary-approx` (l.228–231) and
  every `Φ ∈ C²((0, ∞))`, `∫_{𝕋ⁿ} Φ'(u) G u dx = 0` and
  `∫_{𝕋ⁿ} Φ''(u) (|∇ₓu|² + u c·∇ₓu) dx = 0`, at every fixed `ε > 0` (the source uses it for
  `0 < ε ≤ 1`).

The integration by parts is classical, on the torus and without boundary terms: the product rule
`∇ₓ·(φ F) = F·∇ₓφ + φ ∇ₓ·F` (`divergence_smul`) and `∫_{𝕋ⁿ} ∇ₓ·(φ F) dx = 0`, since every
coordinate `φ Fᵢ` is `C¹` and periodic (`integral_fderiv_eq_zero_of_isPeriodic`). The integrals
exist because every function involved is continuous and the cell has volume `1`
(`memLp_torus_of_continuous`). For the solution, testing the pointwise equation `b·∇ₓu = ε G u`
(`inner_gradient_eq_mul_divergence`) against `Φ'(u)` gives
`ε ∫ Φ'(u) G u dx = ∫ Φ'(u) b·∇ₓu dx`, which vanishes by `eq:drift-cancellation`
(`IsCorrectedStationaryDensity.integral_deriv_mul_inner_gradient_eq_zero`, for `Φ ∈ C¹((0, ∞))`);
then divide by `ε > 0`. Since `Φ'` is `C¹` on the open set `(0, ∞)`, the test function `Φ'(u)` is
`C¹` and periodic (`IsCorrectedStationaryDensity.contDiff_comp`), and the chain rule
`gradient_comp` at the point `u(x) > 0` gives `∇ₓ(Φ'(u)) = Φ''(u) ∇ₓu`. The integration by parts
with `φ = Φ'(u)` and `F = ∇ₓu + u c` then gives
`∫ Φ'(u) G u dx = −∫ Φ''(u) (|∇ₓu|² + u c·∇ₓu) dx`.

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity, which puts the values of `u` in the
domain `(0, ∞)` of `Φ`, is the proved `IsCorrectedStationaryDensity.pos` (the Kato–Hopf route).
Nothing here assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity,
or the existence or uniqueness of the solution: the solution `u` is given.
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

/-- **Integration by parts on `𝕋ⁿ`**: `∫_{𝕋ⁿ} φ ∇·F dx = −∫_{𝕋ⁿ} F·∇φ dx` for a `C¹` periodic
function `φ` and a `C¹` periodic vector field `F`, since `∇·(φF) = F·∇φ + φ ∇·F` has integral
zero. The integrations by parts in the proof of `thm:stationary-bounds`
(`main-ndim-projection.tex` l.1704–1926, in Steps 1 to 4: graph nodes
`thm:stationary-bounds#log-H1`, `thm:stationary-bounds#entropy-seed`, `eq:positive-power-energy`
and `eq:negative-power-energy`) are of this form. -/
theorem integral_mul_divergence_eq_neg_integral_inner_gradient {φ : Vec n → ℝ}
    {F : Vec n → Vec n} (hφ : ContDiff ℝ 1 φ) (hφ_per : IsPeriodic φ) (hF : ContDiff ℝ 1 F)
    (hF_per : IsPeriodic F) :
    ∫ x, φ x * divergence F x ∂torusVolume = -∫ x, ⟪F x, ∇ φ x⟫ ∂torusVolume := by
  have hper : IsPeriodic fun y => φ y • F y := fun z y => by
    simp only [hφ_per z y, hF_per z y]
  -- `∇·(φ F) = F·∇φ + φ ∇·F`, and `∇·(φ F)` has integral zero
  have h0 : ∫ x, divergence (fun y => φ y • F y) x ∂torusVolume = 0 :=
    integral_divergence_eq_zero (hφ.smul hF) hper
  have hpt : ∀ x, divergence (fun y => φ y • F y) x = ⟪F x, ∇ φ x⟫ + φ x * divergence F x :=
    fun x => divergence_smul (hφ.differentiable one_ne_zero x) (hF.differentiable one_ne_zero x)
  simp only [hpt] at h0
  rw [integral_add (integrable_torus_of_continuous (hF.continuous.inner (continuous_gradient hφ)))
    (integrable_torus_of_continuous
      (hφ.continuous.fun_mul (continuous_divergence_of_contDiff hF)))] at h0
  linarith

/-! ### The tested equation -/

/-- **Testing the stationary equation against `Φ'(u)`** (proof of `thm:stationary-bounds`,
`main-ndim-projection.tex` l.1667–1678, and its tests at l.1704, 1739, 1791 and 1896, in the graph
nodes `thm:stationary-bounds#log-H1`, `thm:stationary-bounds#entropy-seed`,
`eq:positive-power-energy` and `eq:negative-power-energy`): for smooth periodic `b` with
`∇ₓ·b = 0`, `ε > 0`, a normalized smooth solution `u` of `eq:stationary-approx` and every
`Φ ∈ C²((0, ∞))`, the transport term vanishes by `eq:drift-cancellation`, so
`∫ Φ'(u) G u dx = 0` with `G u = ∇ₓ·(∇ₓu + c u)` and `c = (D_x b) b`, and integrating by parts,
`∫ Φ''(u) (|∇ₓu|² + u c·∇ₓu) dx = 0`. -/
theorem IsCorrectedStationaryDensity.integral_deriv_mul_diffusionOperator_eq_zero
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) :
    ∫ x, deriv Φ (u x) * diffusionOperator b u x ∂torusVolume = 0 ∧
      ∫ x, deriv (deriv Φ) (u x) * (‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫)
        ∂torusVolume = 0 := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hus : ContDiff ℝ ∞ u := hu.1
  have hup : IsPeriodic u := hu.2.1
  -- `Φ'` is `C¹` on the open set `(0, ∞)`, so `Φ'(u)` is `C¹` and periodic
  have hΦ' : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
    hΦ.deriv_of_isOpen isOpen_Ioi one_add_one_eq_two.le
  obtain ⟨hφ, hφ_per⟩ := hu.contDiff_comp hb hb_per hε (k := 1) hΦ'
  -- the transport term vanishes: `∫ Φ'(u) b·∇u = 0`
  have hT : ∫ x, deriv Φ (u x) * ⟪b x, ∇ u x⟫ ∂torusVolume = 0 := by
    obtain ⟨h1, h2⟩ := hu.integral_deriv_mul_inner_gradient_eq_zero hb hb_per hb_div hε
      (hΦ.of_le one_le_two)
    exact h1.trans h2
  -- testing `b·∇u = ε G u` against `Φ'(u)` and dividing by `ε`: `∫ Φ'(u) G u = 0`, where
  -- `G u x = diffusionOperator b u x` is by definition `∇·(∇u + u c)` at `x`
  have hG : ∫ x, deriv Φ (u x) *
      divergence (fun x' => ∇ u x' + u x' • acceleration b x') x ∂torusVolume = 0 := by
    have h : ε * ∫ x, deriv Φ (u x) *
        divergence (fun x' => ∇ u x' + u x' • acceleration b x') x ∂torusVolume = 0 := by
      rw [← integral_const_mul]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans hT
      rw [inner_gradient_eq_mul_divergence hb hb_div hu x]
      ring
    exact (mul_eq_zero.1 h).resolve_left hε.ne'
  refine ⟨hG, ?_⟩
  -- integrating by parts with `φ = Φ'(u)` and `F = ∇u + u c`
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hV : ContDiff ℝ ∞ fun x' => ∇ u x' + u x' • acceleration b x' :=
    (contDiff_gradient hus).add (hus.smul hc)
  have hV_per : IsPeriodic fun x' => ∇ u x' + u x' • acceleration b x' := fun z x => by
    simp only [isPeriodic_gradient hup z x, hup z x, hb_per.isPeriodic_acceleration z x]
  have hIBP := integral_mul_divergence_eq_neg_integral_inner_gradient hφ hφ_per
    (hV.of_le (by simp)) hV_per
  -- the chain rule at `u(x) > 0`: `(∇u + u c)·∇(Φ'(u)) = Φ''(u) (|∇u|² + u c·∇u)`
  have hpt : ∀ x, ⟪∇ u x + u x • acceleration b x, ∇ (fun x' => deriv Φ (u x')) x⟫ =
      deriv (deriv Φ) (u x) * (‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫) := fun x => by
    have hΦx : DifferentiableAt ℝ (deriv Φ) (u x) :=
      (hΦ'.contDiffAt (Ioi_mem_nhds (hpos x))).differentiableAt one_ne_zero
    rw [gradient_comp hΦx (hus.differentiable (by simp) x), real_inner_smul_right,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [hpt] at hIBP
  rw [hG] at hIBP
  linarith

end StationaryKFP
