/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Macroscopic.WeakEquation

/-!
# The exact first-integral identity

Graph node `eq:exact-first-integral-test` of `main-ndim-projection.tex` (commit `1f1676f`,
l.3993–4006), from Step 2 of the proof of `thm:selected-stationary-limit`. Let `φ ∈ 𝓘_b` be a
Sobolev first integral (`eq:first-integral-space`, l.420–427): `φ ∈ H¹(𝕋ⁿ)` and `b·∇ₓφ = 0`
almost everywhere. Then the weak transport pairing of `eq:weak-operators` (l.663–672) vanishes
against `φ`: `⟨b·∇ₓw, φ⟩ = −∫ w b·∇ₓφ dx = 0` for every `w`. The weak stationary equation
`b·∇ₓu_ε = ε G u_ε` of `eq:stationary-u` (l.1064–1072) holds against the `H¹` test function `φ`,
so `ε ⟨G u_ε, φ⟩ = 0`, and since `ε > 0`, division by `ε` gives the exact identity
`∫_{𝕋ⁿ} (∇ₓu_ε + c u_ε)·∇ₓφ dx = 0` at every fixed `ε > 0`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **The transport pairing vanishes on first integrals** (graph node
`eq:exact-first-integral-test`, `main-ndim-projection.tex` l.3996–3999, with the weak transport
operator of `eq:weak-operators` at l.663–672). If `φ ∈ 𝓘_b`, then
`⟨b·∇ₓw, φ⟩ = −∫ w b·∇ₓφ dx = 0` for every `w`, because `b·∇ₓφ = 0` almost everywhere. -/
theorem weakTransport_eq_zero_of_isFirstIntegral {b : Vec n → Vec n} (w : Vec n → ℝ)
    {φ : Vec n → ℝ} {Dφ : Vec n → Vec n} (hφ : IsFirstIntegral b φ Dφ) :
    weakTransport b w φ Dφ = 0 := by
  rw [weakTransport, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae hφ.2] with x hx
  simp [hx]

/-- **The exact first-integral identity** (graph node `eq:exact-first-integral-test`,
`main-ndim-projection.tex` l.3993–4006). For smooth, `ℤⁿ`-periodic, divergence-free `b` and
`ε > 0`, a normalized stationary density `u_ε` of `eq:stationary-approx` satisfies
`∫_{𝕋ⁿ} (∇ₓu_ε + c u_ε)·∇ₓφ dx = 0` for every Sobolev first integral `φ ∈ 𝓘_b`: the weak
stationary equation `eq:stationary-u` (l.1064–1072) gives `0 = ⟨b·∇ₓu_ε, φ⟩ = ε ⟨G u_ε, φ⟩`. -/
theorem integral_inner_eq_zero_of_isFirstIntegral {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε)
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) {φ : Vec n → ℝ}
    {Dφ : Vec n → Vec n} (hφ : IsFirstIntegral b φ Dφ) :
    ∫ x, ⟪∇ u x + u x • acceleration b x, Dφ x⟫ ∂torusVolume = 0 := by
  have h := weakTransport_eq_mul_weakDiffusion hb hb_per hb_div hu hφ.1
  rw [weakTransport_eq_zero_of_isFirstIntegral u hφ, weakDiffusion, eq_comm, mul_eq_zero,
    neg_eq_zero] at h
  exact h.resolve_left hε.ne'

end StationaryKFP
