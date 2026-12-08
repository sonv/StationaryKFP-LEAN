/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Poincare
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The anchored Poincaré inequality on `𝕋ⁿ`

The anchored Poincaré inequality `eq:anchored-poincare` of `main-ndim-projection.tex` (commit
`1f1676f`), l.1859–1893: for every `m > 0` there is `C` such that
`‖f‖_{L²(𝕋ⁿ)} ≤ C (‖∇f‖_{L²(𝕋ⁿ)} + ‖f‖_{L²(E)})` for every measurable `E` with `|E ∩ 𝕋ⁿ| ≥ m`.
Here `‖·‖_{L²(E)}` is the norm on `E ∩ 𝕋ⁿ`, `eLpNorm · 2 (torusVolume.restrict E)`, and
`|E ∩ 𝕋ⁿ|` is `torusVolume E`. This is graph node `eq:anchored-poincare`,
proved here as
* `exists_torusL2Norm_le_anchored`, for `C¹` functions `f` on `ℝⁿ`.

The source states the inequality for `f ∈ H¹(𝕋ⁿ)`. Its one use,
`thm:stationary-bounds#inverse-seed`, applies it to the smooth `u_ε^{−p/2}`, so the `C¹` form is
the one proved, on the route "smooth functions first, then one density lemma" of ruling R6. The
inequality for general `H¹` functions is not proved here. Periodicity is not needed: the norms are
taken on the open unit cube, which carries `torusVolume`. The lemma is general and independent of
`b`, `ε` and the solution `u_ε`.

The proof is the source's (l.1872–1893), except that it bounds the mean on `E` by Minkowski's
inequality where the source uses the Cauchy–Schwarz inequality; both give the same bound. Let
`f̄ = ∫_{𝕋ⁿ} f` and `C_P` be the constant of the Poincaré–Wirtinger inequality
`exists_torusL2Norm_sub_integral_le` of `StationaryKFP.Torus.Poincare` (graph node
`ext:poincare-torus`), which is consumed, not re-proved.
* On `E`, `|f̄| |E ∩ 𝕋ⁿ|^{1/2} = ‖f̄‖_{L²(E)} ≤ ‖f − f̄‖_{L²(E)} + ‖f‖_{L²(E)}
  ≤ ‖f − f̄‖_{L²(𝕋ⁿ)} + ‖f‖_{L²(E)}`, and `|E ∩ 𝕋ⁿ|^{1/2} ≥ m^{1/2}`.
* The cell has volume `1`, so `‖f‖_{L²(𝕋ⁿ)} ≤ ‖f − f̄‖_{L²(𝕋ⁿ)} + |f̄|`.
* With `‖f − f̄‖_{L²(𝕋ⁿ)} ≤ C_P ‖∇f‖_{L²(𝕋ⁿ)}`, this gives the inequality with the explicit
  constant `C = C_P + m^{−1/2} (C_P + 1)`.

The computation is in `ℝ≥0∞`; the only division is by `m^{1/2}`, which is positive and finite.
The measurability of `E` is not used.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- `‖f‖_{L²(𝕋ⁿ)} ≤ ‖f − c‖_{L²(𝕋ⁿ)} + |c|` for every constant `c`, by Minkowski's inequality,
since the cell has volume `1`. -/
private theorem torusL2Norm_le_torusL2Norm_sub_const_add (f : Vec n → ℝ) (c : ℝ) :
    torusL2Norm f ≤ torusL2Norm (fun x => f x - c) + ‖c‖ₑ := by
  have h : f = (fun x => f x - c) + fun _ => c := by
    ext x
    simp
  calc torusL2Norm f = eLpNorm ((fun x => f x - c) + fun _ => c) 2 torusVolume := by
        rw [← h]
        rfl
    _ ≤ eLpNorm (fun x => f x - c) 2 torusVolume + eLpNorm (fun _ => c) 2 torusVolume :=
        eLpNorm_add_le one_le_two
    _ = torusL2Norm (fun x => f x - c) + ‖c‖ₑ := by
        rw [eLpNorm_const' c two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
          volume_unitCube, ENNReal.one_rpow, mul_one]
        rfl

/-- `|c| |E ∩ 𝕋ⁿ|^{1/2} ≤ ‖f − c‖_{L²(𝕋ⁿ)} + ‖f‖_{L²(E)}` for every constant `c` and every set
`E`: Minkowski's inequality on `E` for `c = (c − f) + f`. -/
private theorem enorm_mul_torusVolume_rpow_le (f : Vec n → ℝ) (c : ℝ) (E : Set (Vec n)) :
    ‖c‖ₑ * torusVolume E ^ (1 / 2 : ℝ) ≤
      torusL2Norm (fun x => f x - c) + eLpNorm f 2 (torusVolume.restrict E) := by
  have h : (fun _ : Vec n => c) = (fun x => c - f x) + f := by
    ext x
    simp
  have hneg : (fun x => c - f x) = -fun x => f x - c := by
    ext x
    simp
  calc ‖c‖ₑ * torusVolume E ^ (1 / 2 : ℝ)
      = eLpNorm (fun _ : Vec n => c) 2 (torusVolume.restrict E) := by
        rw [eLpNorm_const' c two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
          ENNReal.toReal_ofNat]
    _ = eLpNorm ((fun x => c - f x) + f) 2 (torusVolume.restrict E) := by rw [← h]
    _ ≤ eLpNorm (fun x => c - f x) 2 (torusVolume.restrict E) +
          eLpNorm f 2 (torusVolume.restrict E) :=
        eLpNorm_add_le one_le_two
    _ ≤ eLpNorm (fun x => c - f x) 2 torusVolume + eLpNorm f 2 (torusVolume.restrict E) := by
        gcongr
        exact Measure.restrict_le_self
    _ = torusL2Norm (fun x => f x - c) + eLpNorm f 2 (torusVolume.restrict E) := by
        rw [hneg, eLpNorm_neg]
        rfl

/-- **The anchored Poincaré inequality** `eq:anchored-poincare` (l.1859–1871; proof
l.1872–1893), for `C¹` functions: for every `m > 0` there is `C` such that
`‖f‖_{L²(𝕋ⁿ)} ≤ C (‖∇ₓ f‖_{L²(𝕋ⁿ)} + ‖f‖_{L²(E)})` for every `C¹` function `f` and every
measurable set `E` with `|E ∩ 𝕋ⁿ| ≥ m`. The proof gives `C = C_P + m^{−1/2} (C_P + 1)`, where
`C_P` is the constant of the Poincaré–Wirtinger inequality `exists_torusL2Norm_sub_integral_le`
(graph node `ext:poincare-torus`), so `C` depends only on `n` and `m`. -/
theorem exists_torusL2Norm_le_anchored {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ≥0, ∀ f : Vec n → ℝ, ContDiff ℝ 1 f → ∀ E : Set (Vec n), MeasurableSet E →
      ENNReal.ofReal m ≤ torusVolume E →
        torusL2Norm f ≤ C * (torusL2Norm (∇ f) + eLpNorm f 2 (torusVolume.restrict E)) := by
  obtain ⟨CP, hCP⟩ := exists_torusL2Norm_sub_integral_le (n := n)
  have hS0 : ENNReal.ofReal m ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hm) ENNReal.ofReal_ne_top).ne'
  have hStop : ENNReal.ofReal m ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hk : ((Real.toNNReal m ^ (-(1 / 2 : ℝ)) : ℝ≥0) : ℝ≥0∞) =
      (ENNReal.ofReal m ^ (1 / 2 : ℝ))⁻¹ := by
    rw [ENNReal.coe_rpow_of_ne_zero (Real.toNNReal_pos.2 hm).ne', ENNReal.rpow_neg]
    rfl
  refine ⟨CP + Real.toNNReal m ^ (-(1 / 2 : ℝ)) * (CP + 1), fun f hf E _ hmE => ?_⟩
  set c : ℝ := ∫ y, f y ∂torusVolume
  set k : ℝ≥0 := Real.toNNReal m ^ (-(1 / 2 : ℝ))
  set D := torusL2Norm (fun x => f x - c)
  set G := torusL2Norm (∇ f)
  set A := eLpNorm f 2 (torusVolume.restrict E)
  have hP : D ≤ CP * G := hCP f hf
  have hmean : ‖c‖ₑ ≤ k * (D + A) := by
    calc ‖c‖ₑ = ‖c‖ₑ * ENNReal.ofReal m ^ (1 / 2 : ℝ) * (ENNReal.ofReal m ^ (1 / 2 : ℝ))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hS0 hStop, mul_one]
      _ ≤ (D + A) * (ENNReal.ofReal m ^ (1 / 2 : ℝ))⁻¹ := by
          gcongr
          calc ‖c‖ₑ * ENNReal.ofReal m ^ (1 / 2 : ℝ) ≤ ‖c‖ₑ * torusVolume E ^ (1 / 2 : ℝ) := by
                gcongr
            _ ≤ D + A := enorm_mul_torusVolume_rpow_le f c E
      _ = k * (D + A) := by rw [hk, mul_comm]
  calc torusL2Norm f ≤ D + ‖c‖ₑ := torusL2Norm_le_torusL2Norm_sub_const_add f c
    _ ≤ D + k * (D + A) := by gcongr
    _ ≤ CP * G + k * (CP * G + A) := by gcongr
    _ ≤ CP * G + k * (CP * G + A) + (CP * A + k * CP * A + k * G) := le_self_add
    _ = ((CP + k * (CP + 1) : ℝ≥0) : ℝ≥0∞) * (G + A) := by
        simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one]
        ring

end StationaryKFP
