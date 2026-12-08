/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Poincare

/-!
# The weighted Poincaré inequality on `𝕋ⁿ`

The weighted Poincaré inequality `‖θ‖_{L²(ρ dx)} ≤ K ‖∇θ‖_{L²(ρ dx)}` on `𝕋ⁿ`, for a weight
`ρ` with `0 < lo ≤ ρ ≤ hi` and a function `θ` with `∫_{𝕋ⁿ} θ ρ = 0`: graph node
`ext:weighted-poincare-torus` of `main-ndim-projection.tex` (commit `1f1676f`), named at
l.2022–2023 ("the weighted Poincaré inequality for the probability measure `u_ε dx`") and used at
l.2022–2028 and l.2084–2088. It is proved in squared form, for `C¹` functions `θ` on `ℝⁿ`:
* `exists_integral_sq_mul_le_weighted`: `∫_{𝕋ⁿ} θ² ρ ≤ (hi / lo) C ∫_{𝕋ⁿ} |∇θ|² ρ`, with `C`
  depending only on `n`, so `K² = (hi / lo) C`.

The source uses this external input of the graph without proof. The `H¹` form,
`exists_integral_sq_mul_le_weighted_h1`, is in
`StationaryKFP.Torus.PoincareH1`.

The proof reduces the inequality to the Poincaré–Wirtinger inequality
`exists_integral_sq_sub_integral_le` of `StationaryKFP.Torus.Poincare`, whose constant `C` it
keeps. With `θ̄ = ∫_{𝕋ⁿ} θ`:
* since `∫ θ ρ = 0`, `∫ (θ − θ̄)² ρ = ∫ θ² ρ − 2 θ̄ ∫ θ ρ + θ̄² ∫ ρ ≥ ∫ θ² ρ`;
* `ρ ≤ hi` gives `∫ (θ − θ̄)² ρ ≤ hi ∫ (θ − θ̄)²`, and the Poincaré–Wirtinger inequality gives
  `∫ (θ − θ̄)² ≤ C ∫ |∇θ|²`;
* `lo ≤ ρ` gives `∫ |∇θ|² ≤ lo⁻¹ ∫ |∇θ|² ρ`.
The integrals exist because `θ` and `∇θ` are continuous, hence bounded on the cube, `ρ` is
essentially bounded, and the cube has volume `1`.
-/

public section

open MeasureTheory
open scoped Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- Subtracting a constant does not decrease a weighted second moment of a function with weighted
mean zero: `∫ θ² ρ ≤ ∫ (θ − c)² ρ` when `∫ θ ρ = 0` and `ρ ≥ 0`, since the difference is
`c² ∫ ρ`. -/
private theorem integral_sq_mul_le_integral_sub_sq_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {θ ρ : α → ℝ} (hA : Integrable (fun x => θ x ^ 2 * ρ x) μ)
    (hB : Integrable (fun x => θ x * ρ x) μ) (hρi : Integrable ρ μ) (hρ0 : 0 ≤ᵐ[μ] ρ)
    (hθρ : ∫ x, θ x * ρ x ∂μ = 0) (c : ℝ) :
    ∫ x, θ x ^ 2 * ρ x ∂μ ≤ ∫ x, (θ x - c) ^ 2 * ρ x ∂μ := by
  have hF : Integrable (fun x => θ x ^ 2 * ρ x + c ^ 2 * ρ x) μ := hA.add (hρi.const_mul (c ^ 2))
  have hkey : ∫ x, (θ x - c) ^ 2 * ρ x ∂μ = ∫ x, θ x ^ 2 * ρ x ∂μ + c ^ 2 * ∫ x, ρ x ∂μ := by
    calc ∫ x, (θ x - c) ^ 2 * ρ x ∂μ
        = ∫ x, θ x ^ 2 * ρ x + c ^ 2 * ρ x - 2 * c * (θ x * ρ x) ∂μ := by
          congr 1
          ext x
          ring
      _ = ∫ x, θ x ^ 2 * ρ x ∂μ + c ^ 2 * ∫ x, ρ x ∂μ := by
          rw [integral_sub hF (hB.const_mul (2 * c)), integral_add hA (hρi.const_mul (c ^ 2)),
            integral_const_mul, integral_const_mul, hθρ, mul_zero, sub_zero]
  rw [hkey]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) (integral_nonneg_of_ae hρ0))

/-- **The weighted Poincaré inequality on `𝕋ⁿ`** (graph node `ext:weighted-poincare-torus`, named
at l.2022–2023): for a weight `ρ` with `lo ≤ ρ ≤ hi` a.e. on the cell, `0 < lo`, and a `C¹`
function `θ` with `∫ θ ρ = 0`, `∫ θ² ρ ≤ (hi / lo) C ∫ ‖∇θ‖² ρ`, with `C` depending only on `n`.
So `K² = (hi / lo) C` in the node's `‖θ‖_{L²(ρ dx)} ≤ K ‖∇θ‖_{L²(ρ dx)}`. The proof takes for `C`
the constant of the Poincaré–Wirtinger inequality `exists_integral_sq_sub_integral_le`. -/
theorem exists_integral_sq_mul_le_weighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lo hi : ℝ) (ρ θ : Vec n → ℝ), 0 < lo →
      AEStronglyMeasurable ρ torusVolume → (∀ᵐ x ∂torusVolume, lo ≤ ρ x ∧ ρ x ≤ hi) →
      ContDiff ℝ 1 θ → ∫ x, θ x * ρ x ∂torusVolume = 0 →
      ∫ x, θ x ^ 2 * ρ x ∂torusVolume ≤ hi / lo * C * ∫ x, ‖∇ θ x‖ ^ 2 * ρ x ∂torusVolume := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_sub_integral_le (n := n)
  refine ⟨C, hC0, fun lo hi ρ θ hlo hρm hρ hθ hθρ => ?_⟩
  have : IsProbabilityMeasure (torusVolume : Measure (Vec n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  -- The cell has positive measure, so `0 < lo ≤ hi`.
  obtain ⟨x₀, hx₀⟩ := hρ.exists
  have hhi : 0 ≤ hi := hlo.le.trans (hx₀.1.trans hx₀.2)
  have hρb : ∀ᵐ x ∂torusVolume, ‖ρ x‖ ≤ hi := hρ.mono fun x hx => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1, hx.2], hx.2⟩
  -- Integrability: `θ` and `∇θ` are continuous, and `ρ` is essentially bounded.
  have hθc : Continuous θ := hθ.continuous
  have hi1 : Integrable θ torusVolume := (memLp_torus_of_continuous hθc).integrable one_le_two
  have hi2 : Integrable (fun x => θ x ^ 2) torusVolume :=
    (memLp_torus_of_continuous (hθc.pow 2)).integrable one_le_two
  have hi3 : Integrable (fun x => (θ x - ∫ y, θ y ∂torusVolume) ^ 2) torusVolume :=
    (memLp_torus_of_continuous ((hθc.sub continuous_const).pow 2)).integrable one_le_two
  have hi4 : Integrable (fun x => ‖∇ θ x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous ((continuous_gradient hθ).norm.pow 2)).integrable one_le_two
  have hiρ : Integrable ρ torusVolume := Integrable.of_bound hρm hi hρb
  -- Subtracting the mean `θ̄` does not decrease the weighted integral.
  have h1 := integral_sq_mul_le_integral_sub_sq_mul (hi2.mul_bdd hρm hρb)
    (hi1.mul_bdd hρm hρb) hiρ (hρ.mono fun x hx => hlo.le.trans hx.1) hθρ
    (∫ y, θ y ∂torusVolume)
  -- `ρ ≤ hi`.
  have h2 : ∫ x, (θ x - ∫ y, θ y ∂torusVolume) ^ 2 * ρ x ∂torusVolume ≤
      hi * ∫ x, (θ x - ∫ y, θ y ∂torusVolume) ^ 2 ∂torusVolume := by
    rw [← integral_const_mul hi]
    refine integral_mono_ae (hi3.mul_bdd hρm hρb) (hi3.const_mul hi) (hρ.mono fun x hx => ?_)
    show (θ x - ∫ y, θ y ∂torusVolume) ^ 2 * ρ x ≤ hi * (θ x - ∫ y, θ y ∂torusVolume) ^ 2
    rw [mul_comm hi]
    exact mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)
  -- `1 ≤ ρ / lo`.
  have h3 : ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume ≤ lo⁻¹ * ∫ x, ‖∇ θ x‖ ^ 2 * ρ x ∂torusVolume := by
    rw [← integral_const_mul lo⁻¹]
    refine integral_mono_ae hi4 ((hi4.mul_bdd hρm hρb).const_mul lo⁻¹)
      (hρ.mono fun x hx => ?_)
    show ‖∇ θ x‖ ^ 2 ≤ lo⁻¹ * (‖∇ θ x‖ ^ 2 * ρ x)
    rw [← div_eq_inv_mul, le_div_iff₀ hlo]
    exact mul_le_mul_of_nonneg_left hx.1 (sq_nonneg _)
  calc ∫ x, θ x ^ 2 * ρ x ∂torusVolume
      ≤ ∫ x, (θ x - ∫ y, θ y ∂torusVolume) ^ 2 * ρ x ∂torusVolume := h1
    _ ≤ hi * ∫ x, (θ x - ∫ y, θ y ∂torusVolume) ^ 2 ∂torusVolume := h2
    _ ≤ hi * (C * ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume) := mul_le_mul_of_nonneg_left (hC θ hθ) hhi
    _ ≤ hi * (C * (lo⁻¹ * ∫ x, ‖∇ θ x‖ ^ 2 * ρ x ∂torusVolume)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC0) hhi
    _ = hi / lo * C * ∫ x, ‖∇ θ x‖ ^ 2 * ρ x ∂torusVolume := by ring

end StationaryKFP
