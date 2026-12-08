/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.IntegrationByParts

/-!
# The drift cancellation for the test functions `Φ'(u)`

Graph node `eq:drift-cancellation` of `main-ndim-projection.tex` (commit `1f1676f`,
l.1667–1676). Every estimate in the proof of `thm:stationary-bounds`
starts from the same cancellation: if `Φ ∈ C¹((0, ∞))`, then, since `∇ₓ·b = 0`,
`∫_{𝕋ⁿ} Φ'(u) b·∇ₓu dx = ∫_{𝕋ⁿ} b·∇ₓ(Φ(u)) dx = 0`. For smooth periodic `b` with `∇ₓ·b = 0`,
this module proves:
* `integral_inner_gradient_eq_zero`: `∫_{𝕋ⁿ} b·∇ₓw dx = 0` for every `C¹` periodic `w`, not only
  for the test functions `w = Φ(u)`;
* `IsCorrectedStationaryDensity.integral_deriv_mul_inner_gradient_eq_zero`: the identity
  `eq:drift-cancellation` for a normalized smooth solution `u` of `eq:stationary-approx`
  (l.228–231) and every `Φ ∈ C¹((0, ∞))`, at every fixed `ε > 0` (the source uses it for
  `0 < ε ≤ 1`).

The integration by parts is classical, on the torus and without boundary terms. Since
`∇ₓ·b = 0`, the product rule `∇ₓ·(w b) = b·∇ₓw + w ∇ₓ·b` (`divergence_smul`) gives
`b·∇ₓw = ∇ₓ·(w b)` pointwise, and `∫_{𝕋ⁿ} ∇ₓ·(w b) dx = ∑ᵢ ∫_{𝕋ⁿ} ∂ᵢ(w bᵢ) dx = 0` because each
`w bᵢ` is `C¹` and periodic (`integral_fderiv_eq_zero_of_isPeriodic`). The integrals exist because
every function involved is continuous and periodic and the cell has volume `1`
(`memLp_torus_of_continuous`). For the solution, `Φ(u)` is `C¹` and periodic
(`IsCorrectedStationaryDensity.contDiff_comp`), and at each `x` the chain rule
`gradient_comp`, applied at the point `u(x) > 0` of the open set `(0, ∞)` where `Φ` is
differentiable, gives `∇ₓ(Φ(u)) = Φ'(u) ∇ₓu`; so the first equality holds pointwise, and the
second is the general cancellation at `w = Φ(u)`.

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

/-! ### The drift cancellation -/

/-- **The transport term integrates to zero** (graph node `eq:drift-cancellation`, second
equality, `main-ndim-projection.tex` l.1667–1676): for a smooth, periodic, divergence-free `b` and
every `C¹` periodic `w`, `∫_{𝕋ⁿ} b·∇ₓ w dx = 0`. -/
theorem integral_inner_gradient_eq_zero {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {w : Vec n → ℝ}
    (hw : ContDiff ℝ 1 w) (hw_per : IsPeriodic w) :
    ∫ x, ⟪b x, ∇ w x⟫ ∂torusVolume = 0 := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hper : IsPeriodic fun y => w y • b y := fun z y => by
    simp only [hw_per z y, hb_per z y]
  -- `∇·(w b) = b·∇w + w ∇·b = b·∇w`, and `∇·(w b)` has integral zero
  have h0 : ∫ x, divergence (fun y => w y • b y) x ∂torusVolume = 0 :=
    integral_divergence_eq_zero (hw.fun_smul hb1) hper
  have hpt : ∀ x, divergence (fun y => w y • b y) x = ⟪b x, ∇ w x⟫ := fun x => by
    rw [divergence_smul (hw.differentiable one_ne_zero x) (hb1.differentiable one_ne_zero x),
      hb_div x, mul_zero, add_zero]
  simpa only [hpt] using h0

/-- **Drift cancellation** `eq:drift-cancellation` (`main-ndim-projection.tex` l.1667–1676): for
`ε > 0`, a normalized smooth solution `u` of `eq:stationary-approx` and every `Φ ∈ C¹((0, ∞))`,
`∫_{𝕋ⁿ} Φ'(u) b·∇ₓ u dx = ∫_{𝕋ⁿ} b·∇ₓ(Φ(u)) dx = 0`, since `∇ₓ·b = 0`. -/
theorem IsCorrectedStationaryDensity.integral_deriv_mul_inner_gradient_eq_zero
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioi 0)) :
    ∫ x, deriv Φ (u x) * ⟪b x, ∇ u x⟫ ∂torusVolume =
        ∫ x, ⟪b x, ∇ (fun x' => Φ (u x')) x⟫ ∂torusVolume ∧
      ∫ x, ⟪b x, ∇ (fun x' => Φ (u x')) x⟫ ∂torusVolume = 0 := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  -- `Φ(u)` is `C¹` and periodic
  obtain ⟨hΦu, hΦu_per⟩ := hu.contDiff_comp hb hb_per hε (k := 1) hΦ
  -- the chain rule at `u(x) > 0`: `Φ'(u) b·∇u = b·(Φ'(u) ∇u) = b·∇(Φ(u))`
  have hpt : ∀ x, deriv Φ (u x) * ⟪b x, ∇ u x⟫ = ⟪b x, ∇ (fun x' => Φ (u x')) x⟫ := fun x => by
    have hΦx : DifferentiableAt ℝ Φ (u x) :=
      (hΦ.contDiffAt (Ioi_mem_nhds (hpos x))).differentiableAt one_ne_zero
    rw [gradient_comp hΦx (hu.1.differentiable (by simp) x), real_inner_smul_right]
  exact ⟨integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_inner_gradient_eq_zero hb hb_per hb_div hΦu hΦu_per⟩

end StationaryKFP
