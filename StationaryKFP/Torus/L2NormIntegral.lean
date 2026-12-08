/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.H1

/-!
# `L²` norms on the torus as real integrals

For a continuous function `g` on `ℝⁿ` with values in a normed group:
* `g` is integrable over the cell (`integrable_torusVolume_of_continuous`);
* the frozen `L²(𝕋ⁿ)` norm `torusL2Norm g = eLpNorm g 2 torusVolume` is the square root of the
  real integral `∫_{𝕋ⁿ} |g|² dx` (`torusL2Norm_eq_ofReal_sqrt_integral`,
  `torusL2Norm_sq_eq_ofReal_integral`);
* so a bound `‖g‖_{L²} ≤ C` with `C ≥ 0` gives `∫_{𝕋ⁿ} |g|² dx ≤ C²`
  (`integral_norm_sq_le_of_torusL2Norm_le`).
No periodicity is needed: `torusVolume` is Lebesgue measure on the unit cell, on which a
continuous function is bounded.

Among others, `Macroscopic/StationaryH3Estimate` uses these lemmas to apply the `ℝ≥0∞` bounds of
`Macroscopic/StationaryBounds` in real integrals. The first three are private helpers of several
modules (for example `Macroscopic/EnergyIdentity`, `Macroscopic/EntropySeed`,
`Macroscopic/MoserStep` and `Macroscopic/InverseSeed`), stated once here as public lemmas.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace StationaryKFP

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- A continuous function is integrable over the cell. -/
theorem integrable_torusVolume_of_continuous {g : Vec n → F} (hg : Continuous g) :
    Integrable g torusVolume :=
  (memLp_torus_of_continuous hg).integrable one_le_two

/-- `‖g‖_{L²(𝕋ⁿ)} = (∫_{𝕋ⁿ} |g|² dx)^{1/2}` for a continuous `g`. -/
theorem torusL2Norm_eq_ofReal_sqrt_integral {g : Vec n → F} (hg : Continuous g) :
    torusL2Norm g = ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume)) := by
  change eLpNorm g 2 torusVolume = _
  rw [(memLp_torus_of_continuous hg).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

/-- `‖g‖²_{L²(𝕋ⁿ)} = ∫_{𝕋ⁿ} |g|² dx` for a continuous `g`. -/
theorem torusL2Norm_sq_eq_ofReal_integral {g : Vec n → F} (hg : Continuous g) :
    torusL2Norm g ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂torusVolume) := by
  rw [torusL2Norm_eq_ofReal_sqrt_integral hg, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

/-- A bound `‖g‖_{L²(𝕋ⁿ)} ≤ C` with `C ≥ 0` gives `∫_{𝕋ⁿ} |g|² dx ≤ C²`, for a continuous `g`. -/
theorem integral_norm_sq_le_of_torusL2Norm_le {g : Vec n → F} (hg : Continuous g) {C : ℝ}
    (hC : 0 ≤ C) (h : torusL2Norm g ≤ ENNReal.ofReal C) :
    ∫ x, ‖g x‖ ^ 2 ∂torusVolume ≤ C ^ 2 := by
  rw [torusL2Norm_eq_ofReal_sqrt_integral hg, ENNReal.ofReal_le_ofReal_iff hC] at h
  calc ∫ x, ‖g x‖ ^ 2 ∂torusVolume = Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
    _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

end StationaryKFP
