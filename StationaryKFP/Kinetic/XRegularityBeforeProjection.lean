/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Kinetic.CommutatorBound
import StationaryKFP.Kinetic.DifferentiatedEnergy
import StationaryKFP.Kinetic.SourceTerm
import StationaryKFP.Kinetic.TransportSymmetricBound

/-!
# The `x`-regularity bound before projecting

The first half of Step 5 ("Absorbing and projecting") of the proof of
`lem:smooth-microscopic-x-regularity` in `main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:smooth-microscopic-x-regularity#first-absorption`, l.2714–2740; the lemma is stated at
l.2486–2507). Let `b` be a smooth `ℤⁿ`-periodic flow, let `h, R ∈ 𝒮_M` satisfy the first equation
`𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` (l.2101–2108) and `Π R = 0`, and write
`h_k = ∂_{x_k} h` (`positionPartial k h`).

- `abs_sum_integral_transportOperator_positionPartial_mul_le_and_absorb` (l.2718–2722): the first
  decrease of `ε_b`. With `C_b` a constant of `eq:x-transport-symmetric-bound`,
  `C_b ‖∇_y∇_x h‖²_𝓗 ≤ (8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗` for `0 < ε ≤ ε_b`.
- `inv_two_mul_sum_integral_norm_gradient_positionPartial_sq_le` is
  `eq:x-regularity-before-projection` (l.2714–2740):
  `(2ε)⁻¹ ‖∇_y∇_x h‖²_𝓗 ≤ C_b (‖∇_x h‖²_𝓗 + ‖∇_y h‖²_𝓗 + ‖h‖²_𝓗) + C_b ε³ ‖∇_x R‖²_𝓗`.

The `𝓗`-norms are integrals over `gaussianPhaseMeasure = M(y) dx dy`: `‖h‖²_𝓗 = ∫ h²`,
`‖∇_y h‖²_𝓗 = ∫ |∇_y h|²`, `‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²`, `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²` and
`‖∇_x R‖²_𝓗 = Σ_k ∫ (∂_k R)²`.

*Proof.* The three bounds of the earlier steps are inserted into the energy identity
`eq:x-differentiated-energy` (`inv_mul_sum_integral_norm_gradient_positionPartial_sq`, graph node
`#differentiate`),
`ε⁻¹ ‖∇_y∇_x h‖²_𝓗 = −Σ_k ⟨𝒯h_k, h_k⟩_𝓗 − ε Σ_k ⟨∂_k R, h_k⟩_𝓗 − Σ_k ⟨[∂_k, 𝒯]h, h_k⟩_𝓗`:
the symmetric bound `eq:x-transport-symmetric-bound`
(`abs_sum_integral_transportOperator_positionPartial_mul_le`, graph node `#transport-symmetric`,
constant `C₁`), the source bound `eq:x-source-bound` (`mul_abs_sum_integral_positionPartial_mul_le`,
graph node `#source-term`, constant `C₂`, every `ε > 0`) and the commutator bound
`eq:x-commutator-bound` (`abs_sum_integral_transportCommutator_mul_le`, graph node `#commutator`,
for `0 < ε ≤ 1`, constant `C₃`). The top-order part `C₁ ‖∇_y∇_x h‖²_𝓗` of the symmetric bound is
at most `(8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗` once `8 C₁ ε < 1`; this is the first statement, with
`ε_b = (8 C₁ + 1)⁻¹`, and it needs no hypothesis on `h`, since `‖∇_y∇_x h‖²_𝓗 ≥ 0`. For
`0 < ε ≤ min 1 (8 C₁ + 1)⁻¹`, the three terms of size `(8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗` are absorbed into
the left side `ε⁻¹ ‖∇_y∇_x h‖²_𝓗`, which leaves `(5/8) ε⁻¹ ‖∇_y∇_x h‖²_𝓗 ≥ (2ε)⁻¹ ‖∇_y∇_x h‖²_𝓗`,
and the constant is `max (C₁ + C₃) C₂`.

The constants `C_b` and `ε_b` depend only on `n` and `b`: they are chosen before `ε`, `h` and `R`,
as the convention of l.641–643 requires.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- `0 ≤ Σ_k ∫ |∇_y h_k|²`, for every `h` (the integrands are nonnegative). -/
private theorem sum_integral_norm_gradient_positionPartial_sq_nonneg
    (h : Vec n × Vec n → ℝ) :
    0 ≤ ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
      ∂gaussianPhaseMeasure :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- `0 ≤ Σ_k ∫ (∂_k f)²`, for every `f` (the integrands are nonnegative). -/
private theorem sum_integral_positionPartial_sq_nonneg (f : Vec n × Vec n → ℝ) :
    0 ≤ ∑ k, ∫ p, positionPartial k f p ^ 2 ∂gaussianPhaseMeasure :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- **The first `ε_b` decrease** (graph node `lem:smooth-microscopic-x-regularity#first-absorption`,
first part of its conclusion: l.2718–2722 of `main-ndim-projection.tex`, in Step 5 "Absorbing and
projecting", l.2714–2740): there is a constant `C_b ≥ 0` of `eq:x-transport-symmetric-bound`
(l.2562–2574), that is, `|Σ_k ⟨𝒯h_k, h_k⟩_𝓗| ≤ C_b (‖∇_x h‖²_𝓗 + ‖∇_y∇_x h‖²_𝓗)` for every
`h ∈ 𝒮_M`, and an `ε_b > 0`, both depending only on `n` and `b`, such that
`C_b ‖∇_y∇_x h‖²_𝓗 ≤ (8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗` for `0 < ε ≤ ε_b`. Here `h_k = ∂_{x_k} h`,
`‖∇_x h‖²_𝓗 = Σ_k ∫ h_k²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. One can take
`ε_b = (8 C_b + 1)⁻¹`; the absorption holds for every `h`. -/
theorem abs_sum_integral_transportOperator_positionPartial_mul_le_and_absorb
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ h : Vec n × Vec n → ℝ, MemSM h →
        |∑ k, ∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
            ∂gaussianPhaseMeasure| ≤
          C * (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
            + ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                ∂gaussianPhaseMeasure)) ∧
      ∃ εb : ℝ, 0 < εb ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ h : Vec n × Vec n → ℝ,
        C * ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
            ∂gaussianPhaseMeasure ≤
          (8 * ε)⁻¹ * ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
            ∂gaussianPhaseMeasure := by
  obtain ⟨C, hC0, hC⟩ := abs_sum_integral_transportOperator_positionPartial_mul_le hb hb_per
  refine ⟨C, hC0, hC, (8 * C + 1)⁻¹, by positivity, fun ε hε hεb h => ?_⟩
  have hε8 : ε * (8 * C + 1) ≤ 1 := by
    have h8 := mul_le_mul_of_nonneg_right hεb (by positivity : (0 : ℝ) ≤ 8 * C + 1)
    rwa [inv_mul_cancel₀ (by positivity)] at h8
  have hCε : C ≤ (8 * ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  exact mul_le_mul_of_nonneg_right hCε (sum_integral_norm_gradient_positionPartial_sq_nonneg h)

/-- **`eq:x-regularity-before-projection`** (graph node
`lem:smooth-microscopic-x-regularity#first-absorption`, second part of its conclusion: l.2714–2740
of `main-ndim-projection.tex`, Step 5 "Absorbing and projecting"): there are constants `C_b ≥ 0`
and `ε_b > 0`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M`
with `𝒯h − ε⁻¹ Lh = −εR` and `Π R = 0` (the hypotheses of `eq:stationary-pair-hypotheses`,
l.2101–2108, that the step uses), with `h_k = ∂_{x_k} h`,
`(2ε)⁻¹ ‖∇_y∇_x h‖²_𝓗 ≤ C_b (‖∇_x h‖²_𝓗 + ‖∇_y h‖²_𝓗 + ‖h‖²_𝓗) + C_b ε³ ‖∇_x R‖²_𝓗`. The three
bounds `eq:x-transport-symmetric-bound`, `eq:x-source-bound` and `eq:x-commutator-bound` are
inserted into `eq:x-differentiated-energy`, and the top-order transport part is absorbed by the
first `ε_b` decrease (`abs_sum_integral_transportOperator_positionPartial_mul_le_and_absorb`). -/
theorem inv_two_mul_sum_integral_norm_gradient_positionPartial_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εb : ℝ, 0 < εb ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        (∀ x, maxwellianProjection R x = 0) →
          (2 * ε)⁻¹ * ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
              ∂gaussianPhaseMeasure ≤
            C * (∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
              + ∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure
              + ∫ p, h p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 3 * ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure := by
  obtain ⟨C₁, hC₁0, hC₁, ε₁, hε₁, habs⟩ :=
    abs_sum_integral_transportOperator_positionPartial_mul_le_and_absorb hb hb_per
  obtain ⟨C₂, hC₂0, hC₂⟩ := mul_abs_sum_integral_positionPartial_mul_le (n := n)
  obtain ⟨C₃, hC₃0, hC₃⟩ := abs_sum_integral_transportCommutator_mul_le hb hb_per 1
  refine ⟨max (C₁ + C₃) C₂, le_max_of_le_right hC₂0, min 1 ε₁, lt_min one_pos hε₁,
    fun ε hε hεb h R hh hR heq hR0 => ?_⟩
  have hid := inv_mul_sum_integral_norm_gradient_positionPartial_sq hb hb_per hh heq
  have hT := hC₁ h hh
  have hA := habs ε hε (hεb.trans (min_le_right _ _)) h
  have hSrc := hC₂ ε hε h R hh hR hR0
  have hCm := hC₃ ε hε (hεb.trans (min_le_left _ _)) h hh
  set S := ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
    ∂gaussianPhaseMeasure
  set X := ∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure
  set Y := ∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure
  set H := ∫ p, h p ^ 2 ∂gaussianPhaseMeasure
  set ρ := ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure
  set T := ∑ k, ∫ p, transportOperator b (positionPartial k h) p * positionPartial k h p
    ∂gaussianPhaseMeasure
  set Src := ∑ k, ∫ p, positionPartial k R p * positionPartial k h p
    ∂gaussianPhaseMeasure
  set Cm := ∑ k, ∫ p, transportCommutator b k h p * positionPartial k h p
    ∂gaussianPhaseMeasure
  have hS : 0 ≤ S := sum_integral_norm_gradient_positionPartial_sq_nonneg h
  have hX : 0 ≤ X := sum_integral_positionPartial_sq_nonneg h
  have hY : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hH : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hρ : 0 ≤ ρ := sum_integral_positionPartial_sq_nonneg R
  have ht : 0 ≤ (8 * ε)⁻¹ * S := mul_nonneg (inv_nonneg.2 (by positivity)) hS
  have e1 : ε⁻¹ * S = 8 * ((8 * ε)⁻¹ * S) := by ring
  have e2 : (2 * ε)⁻¹ * S = 4 * ((8 * ε)⁻¹ * S) := by ring
  have hSrc' : ε * -Src ≤ ε * |Src| := mul_le_mul_of_nonneg_left (neg_le_abs Src) hε.le
  have hC₁YH : 0 ≤ C₁ * (Y + H) := mul_nonneg hC₁0 (add_nonneg hY hH)
  have hM₁ : (C₁ + C₃) * (X + Y + H) ≤ max (C₁ + C₃) C₂ * (X + Y + H) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (add_nonneg hX hY) hH)
  have hM₂ : C₂ * ε ^ 3 * ρ ≤ max (C₁ + C₃) C₂ * ε ^ 3 * ρ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε.le 3)) hρ
  linarith [neg_le_abs T, neg_le_abs Cm]

end StationaryKFP
