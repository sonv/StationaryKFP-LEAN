/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.OrnsteinUhlenbeck
import StationaryKFP.Gaussian.Basic

/-!
# The stationary kinetic equation in centered variables

Graph node `eq:phi` of `main-ndim-projection.tex` (commit `1f1676f`, display l.1160–1164, derived
at l.1154–1164). In the centered variables `(x, y)`, `y = v − b(x)`, the stationary kinetic
Fokker–Planck equation `eq:stationary-kfp` (l.221–226) for `ρ` becomes `𝒯φ − ε⁻¹ Lφ = 0` for the
centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` of `eq:approx-1` (l.1074–1081). Here `𝒯` is the
transport operator of l.1120–1129 and `L = Δ_y − y·∇_y` is the Ornstein–Uhlenbeck operator.

Both halves of the computation read `M(y) φ(x, y) = ρ(x, b(x) + y)` in the physical velocity
`v = b(x) + y`:

- the transport operator conjugates free transport, so `M 𝒯φ = ∇ₓ·(vρ)` at fixed `v`: the function
  that `𝒯` differentiates is `x′ ↦ M(v − b(x′)) φ(x′, v − b(x′)) v = ρ(x′, v) v`;
- the Gaussian conjugation of graph node `eq:phi#gaussian-conjugation` (l.1154–1159) turns the
  velocity terms `ε⁻¹[∇_v·((b − v)ρ) − Δ_v ρ]` into `−ε⁻¹ M Lφ`.

So `M(y) (𝒯φ − ε⁻¹ Lφ)(x, y)` is the left-hand side of `eq:stationary-kfp` at `(x, b(x) + y)`.
The source leaves the solution notion implicit; here `ρ` is a smooth classical solution, and the
identity holds at every point. The conjugation needs `y ↦ φ(x, y)` to be `C²`, which holds because
`ρ`, `b` and `M` are smooth and `M > 0`.
-/

public section

open scoped ContDiff Laplacian

namespace StationaryKFP

variable {n : ℕ}

/-- The centered profile of `eq:approx-1` undoes the Gaussian weight:
`M(y) φ(x, y) = ρ(x, b(x) + y)`. -/
private theorem maxwellian_mul_centeredProfile (b : Vec n → Vec n) (ρ : Vec n × Vec n → ℝ)
    (x y : Vec n) : maxwellian y * centeredProfile b ρ (x, y) = ρ (x, b x + y) :=
  mul_div_cancel₀ _ (maxwellian_pos y).ne'

/-- The centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` of a smooth `ρ` is smooth when `b` is,
since `M` is smooth and positive. -/
private theorem contDiff_centeredProfile {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {ρ : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (centeredProfile b ρ) :=
  (hρ.comp (contDiff_fst.prodMk ((hb.comp contDiff_fst).add contDiff_snd))).fun_div
    (contDiff_maxwellian.comp contDiff_snd) fun p => (maxwellian_pos p.2).ne'

/-- The transport operator conjugates free transport (l.1124–1129): at the physical velocity
`v = b(x) + y`, `𝒯φ(x, y) = M(y)⁻¹ ∇ₓ·(ρ(·, v) v)(x)` for the centered profile `φ` of `ρ`. -/
private theorem transportOperator_centeredProfile (b : Vec n → Vec n) (ρ : Vec n × Vec n → ℝ)
    (x y : Vec n) :
    transportOperator b (centeredProfile b ρ) (x, y) =
      (maxwellian y)⁻¹ * divergence (fun x' => ρ (x', b x + y) • (b x + y)) x := by
  simp only [transportOperator, maxwellian_mul_centeredProfile, add_sub_cancel]

/-- The Gaussian conjugation of graph node `eq:phi#gaussian-conjugation` (l.1154–1159) for the
centered profile `φ` of `ρ`: at the physical velocity `v = b(x) + y`,
`M(y)⁻¹ [∇_v·((b(x) − v)ρ(x, v)) − Δ_v ρ(x, v)] = −Lφ(x, y)`. -/
private theorem maxwellian_inv_mul_velocity_part_centeredProfile {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {ρ : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x y : Vec n) :
    (maxwellian y)⁻¹ *
        (divergence (fun v' => ρ (x, v') • (b x - v')) (b x + y)
          - Δ (fun v' => ρ (x, v')) (b x + y)) =
      -ornsteinUhlenbeck (centeredProfile b ρ) (x, y) := by
  have hφ : ContDiff ℝ 2 fun y' => centeredProfile b ρ (x, y') :=
    contDiff_infty.1 ((contDiff_centeredProfile hb hρ).comp (contDiff_const.prodMk contDiff_id)) 2
  have h := maxwellian_inv_mul_velocity_part b (centeredProfile b ρ) x (b x + y) hφ
  simp only [maxwellian_mul_centeredProfile, add_sub_cancel, add_sub_cancel_left] at h
  exact h

/-- **The stationary kinetic equation in centered variables** (graph node `eq:phi`,
`main-ndim-projection.tex` l.1160–1164, derived at l.1154–1164): if a smooth `ρ` solves the
stationary kinetic Fokker–Planck equation `eq:stationary-kfp` (l.221–226) at every point, then its
centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` of `eq:approx-1` (l.1074–1081) solves
`𝒯φ − ε⁻¹ Lφ = 0` at every point `(x, y)`, where `𝒯` is the transport operator of l.1120–1129. -/
theorem transportOperator_sub_ornsteinUhlenbeck_centeredProfile {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_eq : ∀ x v, stationaryKFPOperator b ε ρ x v = 0) (p : Vec n × Vec n) :
    transportOperator b (centeredProfile b ρ) p
      - ε⁻¹ * ornsteinUhlenbeck (centeredProfile b ρ) p = 0 := by
  obtain ⟨x, y⟩ := p
  have hK := hρ_eq x (b x + y)
  rw [stationaryKFPOperator] at hK
  have hL := maxwellian_inv_mul_velocity_part_centeredProfile hb hρ x y
  rw [transportOperator_centeredProfile]
  linear_combination (-ε⁻¹) * hL + (maxwellian y)⁻¹ * hK

end StationaryKFP
