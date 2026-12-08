/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.PowerEnergy
import StationaryKFP.Torus.AnchoredPoincare
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.H1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The anchor set and the inverse seed, for a given upper bound

Step 4 of the proof of `thm:stationary-bounds` in `main-ndim-projection.tex` (commit `1f1676f`,
l.1840–1943), in the form "for a given upper bound `u ≤ C`". The bound itself is `eq:u-upper`
(Step 3, graph node `thm:stationary-bounds#positive-moser`), which is not used here: the two
results below take any bound `C > 0`, and `StationaryKFP.Macroscopic.StationaryBounds` substitutes
the constant `C_b` of `eq:u-upper` for it. This module proves:
* `ofReal_one_div_two_mul_le_torusVolume_setOf`: graph node `thm:stationary-bounds#anchor-set`
  (`eq:anchor-set`, l.1840–1858) for a given bound: if a continuous `u` satisfies `u ≤ C`
  everywhere, with `C > 0`, and `∫_{𝕋ⁿ} u dx = 1`, then `E = {u ≥ 1/2}` has `|E| ≥ 1/(2C)`;
* `exists_eLpNorm_inv_le_of_forall_le`: graph node `thm:stationary-bounds#inverse-seed`
  (`eq:inverse-seed`, l.1927–1943) for a given bound: for every `C > 0` there are `p₀ ∈ (0, 1]`
  and `K ≥ 0`, depending only on `n`, `b` and `C`, such that `‖u⁻¹‖_{L^{p₀}} ≤ K` for every
  `ε > 0` and every normalized smooth solution `u` of `eq:stationary-approx` with `u ≤ C`.
Here `|E|` is `torusVolume E`, `‖g‖_{Lᵖ}` is `eLpNorm g (ENNReal.ofReal p) torusVolume`, `‖f‖_{L²}`
is the frozen `torusL2Norm f`, and `‖f‖_{L²(E)}` is `eLpNorm f 2 (torusVolume.restrict E)`. The
source states Step 4 for `0 < ε ≤ 1`; no step uses `ε ≤ 1`.

The routes are the source's. For the anchor set (l.1843–1858): `E` is closed, hence measurable,
`u ≤ C` on `E`, `u < 1/2` off `E`, and the cell has volume `1`, so
`1 = ∫_E u dx + ∫_{𝕋ⁿ∖E} u dx ≤ C |E| + 1/2`. For the inverse seed (l.1927–1943), let `m = 1/(2C)`,
let `C_A` be the constant of the anchored Poincaré inequality `exists_torusL2Norm_le_anchored`
(graph node `eq:anchored-poincare`, proved for every `C¹` function and applied here
to `f = u^{−p₀/2}`, its covered use site) for `m`, and let `C_N` be the constant of the energy
inequality for negative powers `exists_integral_norm_gradient_rpow_neg_sq_le` (graph node
`eq:negative-power-energy`). The exponent `p₀ = min 1 (1/(4 (C_A² C_N + 1)))`
satisfies `0 < p₀ ≤ 1` and `C_A (C_N p₀)^{1/2} ≤ 1/2`, and `K = (8 C_A²)^{1/p₀}`; both are
chosen before `ε` and `u`. For a solution `u ≤ C`:
* `E = {u ≥ 1/2}` has `|E| ≥ m`, by the anchor set;
* `f = u^{−p₀/2}` is `C¹` (`IsCorrectedStationaryDensity.contDiff_comp`, graph node
  `thm:stationary-bounds#fixed-eps-regularity`), and `f ≤ 2^{p₀/2} ≤ √2` on `E`, so
  `‖f‖_{L²(E)} ≤ √2` (`E` has measure at most `1`);
* the energy inequality `‖∇ₓf‖²_{L²} ≤ C_N p₀ ‖f‖²_{L²}` gives
  `‖∇ₓf‖_{L²} ≤ (C_N p₀)^{1/2} ‖f‖_{L²}`;
* the anchored Poincaré inequality gives
  `‖f‖_{L²} ≤ C_A ((C_N p₀)^{1/2} ‖f‖_{L²} + √2) ≤ ‖f‖_{L²}/2 + √2 C_A`.
The norm `‖f‖_{L²}` is finite because `f` is continuous, `u` being continuous and positive (the
fixed-`ε` regularity of l.1662–1665), so the computation is in real numbers, with
`‖f‖_{L²} = (∫_{𝕋ⁿ} f² dx)^{1/2}`. Absorbing gives `‖f‖_{L²} ≤ 2√2 C_A`, and
`‖u⁻¹‖_{L^{p₀}} = (∫_{𝕋ⁿ} u^{−p₀} dx)^{1/p₀} = (‖f‖²_{L²})^{1/p₀} ≤ (8 C_A²)^{1/p₀}`.

The anchor set holds for every continuous function. For the inverse seed, the smoothness, the
periodicity and the normalization of the solution `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity, which makes `f = u^{−p₀/2}` smooth
and `u⁻¹` continuous, is the proved `IsCorrectedStationaryDensity.pos`. Nothing here assumes the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the existence or
uniqueness of the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ### Functions on the torus -/

/-- Every set has measure at most `1` in `𝕋ⁿ`, since the cell has volume `1`. -/
private theorem torusVolume_le_one (s : Set (Vec n)) : torusVolume s ≤ 1 :=
  (measure_mono (μ := (torusVolume : Measure (Vec n))) (Set.subset_univ s)).trans_eq
    (by rw [Measure.restrict_apply_univ, volume_unitCube])

/-- `‖g‖_{L²(𝕋ⁿ)} = (∫_{𝕋ⁿ} |g|² dx)^{1/2}` for a continuous `g`. -/
private theorem torusL2Norm_eq_ofReal_sqrt {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hg : Continuous g) :
    torusL2Norm g = ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume)) := by
  change eLpNorm g 2 torusVolume = _
  rw [(memLp_torus_of_continuous hg).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

/-! ### Real powers -/

/-- `s^{−p/2} ≤ 2^{p/2} ≤ √2` for `s ≥ 1/2` and `0 < p ≤ 1`. -/
private theorem rpow_neg_div_two_le_sqrt_two {s p : ℝ} (hs : 1 / 2 ≤ s) (hp : 0 < p)
    (hp1 : p ≤ 1) : s ^ (-p / 2) ≤ Real.sqrt 2 := by
  calc s ^ (-p / 2) ≤ (1 / 2 : ℝ) ^ (-p / 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hs (by linarith)
    _ = (2 : ℝ) ^ (p / 2) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div, neg_neg]
    _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm

/-! ### Step 4 for a given upper bound -/

/-- **The anchor set** (graph node `thm:stationary-bounds#anchor-set`, Step 4, l.1843–1858, for a
given upper bound): if a continuous `u` satisfies `u ≤ C` everywhere, with `C > 0`, and
`∫_{𝕋ⁿ} u dx = 1`, then `E = {u ≥ 1/2}` has `|E| ≥ 1/(2C)`, since `1 ≤ C |E| + 1/2`. -/
theorem ofReal_one_div_two_mul_le_torusVolume_setOf {u : Vec n → ℝ} (hu : Continuous u) {C : ℝ}
    (hC : 0 < C) (hle : ∀ x, u x ≤ C) (hmass : ∫ x, u x ∂torusVolume = 1) :
    ENNReal.ofReal (1 / (2 * C)) ≤ torusVolume {x | 1 / 2 ≤ u x} := by
  have hE : MeasurableSet {x | 1 / 2 ≤ u x} := measurableSet_le measurable_const hu.measurable
  have hint : Integrable u torusVolume := (memLp_torus_of_continuous hu).integrable one_le_two
  -- `∫_E u ≤ C |E|`, since `u ≤ C`
  have h1 : ∫ x in {x | 1 / 2 ≤ u x}, u x ∂torusVolume ≤
      C * torusVolume.real {x | 1 / 2 ≤ u x} := by
    calc ∫ x in {x | 1 / 2 ≤ u x}, u x ∂torusVolume
        ≤ ∫ _ in {x | 1 / 2 ≤ u x}, C ∂torusVolume :=
          setIntegral_mono_on hint.integrableOn integrableOn_const hE fun x _ => hle x
      _ = C * torusVolume.real {x | 1 / 2 ≤ u x} := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  -- `∫_{𝕋ⁿ∖E} u ≤ 1/2`, since `u < 1/2` off `E` and `|𝕋ⁿ∖E| ≤ 1`
  have hEc : torusVolume.real {x | 1 / 2 ≤ u x}ᶜ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((torusVolume_le_one _).trans_eq ENNReal.ofReal_one.symm)
  have h2 : ∫ x in {x | 1 / 2 ≤ u x}ᶜ, u x ∂torusVolume ≤ 1 / 2 := by
    calc ∫ x in {x | 1 / 2 ≤ u x}ᶜ, u x ∂torusVolume
        ≤ ∫ _ in {x | 1 / 2 ≤ u x}ᶜ, (1 / 2 : ℝ) ∂torusVolume :=
          setIntegral_mono_on hint.integrableOn integrableOn_const hE.compl fun x hx => by
            rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
            exact hx.le
      _ = 1 / 2 * torusVolume.real {x | 1 / 2 ≤ u x}ᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 1 / 2 := by linarith
  -- `1 = ∫ u ≤ C |E| + 1/2`
  have h3 := integral_add_compl hE hint
  have h4 : 1 / (2 * C) ≤ torusVolume.real {x | 1 / 2 ≤ u x} := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc ENNReal.ofReal (1 / (2 * C)) ≤ ENNReal.ofReal (torusVolume.real {x | 1 / 2 ≤ u x}) :=
        ENNReal.ofReal_le_ofReal h4
    _ = torusVolume {x | 1 / 2 ≤ u x} := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **The inverse seed for a given upper bound** (graph node `thm:stationary-bounds#inverse-seed`,
Step 4, l.1927–1943): for every `C > 0` there are `p₀ ∈ (0, 1]` and `K ≥ 0`, depending only on `n`,
`b` and `C`, such that `‖u⁻¹‖_{L^{p₀}} ≤ K` for every `ε > 0` and every normalized smooth solution
`u` of `eq:stationary-approx` with `u ≤ C`. -/
theorem exists_eLpNorm_inv_le_of_forall_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {C : ℝ} (hC : 0 < C) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u → (∀ x, u x ≤ C) →
        eLpNorm (fun x => (u x)⁻¹) (ENNReal.ofReal p₀) torusVolume ≤ ENNReal.ofReal K := by
  -- the constants `C_A` (anchored Poincaré, for `m = 1/(2C)`) and `C_N` (negative powers)
  obtain ⟨CA, hCA⟩ := exists_torusL2Norm_le_anchored (n := n) (m := 1 / (2 * C)) (by positivity)
  obtain ⟨CN, hCN0, hCN⟩ := exists_integral_norm_gradient_rpow_neg_sq_le hb hb_per hb_div
  have hCA0 : (0 : ℝ) ≤ CA := CA.coe_nonneg
  have hX : 0 ≤ (CA : ℝ) ^ 2 * CN := mul_nonneg (sq_nonneg _) hCN0
  -- the exponent `p₀ ∈ (0, 1]`, with `C_A (C_N p₀)^{1/2} ≤ 1/2`
  obtain ⟨p₀, hp₀_def⟩ : ∃ p : ℝ, p = min 1 (1 / (4 * ((CA : ℝ) ^ 2 * CN + 1))) := ⟨_, rfl⟩
  have hp₀ : 0 < p₀ := by
    rw [hp₀_def]
    exact lt_min one_pos (div_pos one_pos (by linarith))
  have hp₀1 : p₀ ≤ 1 := by
    rw [hp₀_def]
    exact min_le_left _ _
  have hsmall : (CA : ℝ) * Real.sqrt (CN * p₀) ≤ 1 / 2 := by
    have h1 : p₀ ≤ 1 / (4 * ((CA : ℝ) ^ 2 * CN + 1)) := by
      rw [hp₀_def]
      exact min_le_right _ _
    have h2 : (CA : ℝ) ^ 2 * CN * (1 / (4 * ((CA : ℝ) ^ 2 * CN + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h3 : ((CA : ℝ) * Real.sqrt (CN * p₀)) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hCN0 hp₀.le)]
      calc (CA : ℝ) ^ 2 * (CN * p₀) = (CA : ℝ) ^ 2 * CN * p₀ := (mul_assoc _ _ _).symm
        _ ≤ (CA : ℝ) ^ 2 * CN * (1 / (4 * ((CA : ℝ) ^ 2 * CN + 1))) :=
          mul_le_mul_of_nonneg_left h1 hX
        _ ≤ 1 / 4 := h2
        _ = (1 / 2) ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ (mul_nonneg hCA0 (Real.sqrt_nonneg _)) (by norm_num)
      two_ne_zero).1 h3
  refine ⟨p₀, hp₀, hp₀1, (8 * (CA : ℝ) ^ 2) ^ p₀⁻¹, Real.rpow_nonneg (by positivity) _,
    fun ε hε u hu hle => ?_⟩
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hcont : Continuous u := hu.1.continuous
  -- `f = u^{−p₀/2}` is `C¹`
  have hΦ : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (-p₀ / 2)) (Set.Ioi 0) := fun s hs =>
    (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.1 hs).ne').contDiffWithinAt
  have hf : ContDiff ℝ 1 fun x => u x ^ (-p₀ / 2) :=
    (hu.contDiff_comp hb hb_per hε (k := 1) hΦ).1
  -- the anchor set `E = {u ≥ 1/2}`, with `|E| ≥ 1/(2C)`
  have hE : MeasurableSet {x | 1 / 2 ≤ u x} := measurableSet_le measurable_const hcont.measurable
  have hmE : ENNReal.ofReal (1 / (2 * C)) ≤ torusVolume {x | 1 / 2 ≤ u x} :=
    ofReal_one_div_two_mul_le_torusVolume_setOf hcont hC hle hu.2.2.2
  -- `‖f‖_{L²(E)} ≤ √2`, since `f ≤ 2^{p₀/2} ≤ √2` on `E`
  have hfE : eLpNorm (fun x => u x ^ (-p₀ / 2)) 2 (torusVolume.restrict {x | 1 / 2 ≤ u x}) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
    have hbd : ∀ᵐ x ∂(torusVolume.restrict {x | 1 / 2 ≤ u x}), ‖u x ^ (-p₀ / 2)‖ ≤ Real.sqrt 2 :=
      ae_restrict_of_forall_mem hE fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos x) _)]
        exact rpow_neg_div_two_le_sqrt_two hx hp₀ hp₀1
    refine (eLpNorm_le_of_ae_bound hf.continuous.aestronglyMeasurable hbd).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_of_le_one_left zero_le
      (ENNReal.rpow_le_one (torusVolume_le_one _) (inv_nonneg.2 ENNReal.toReal_nonneg))
  -- the `L²` norms of `f` and `∇ₓf` as real numbers `√I` and `√J`
  obtain ⟨I, hI_def⟩ : ∃ I : ℝ, ∫ x, (u x ^ (-p₀ / 2)) ^ 2 ∂torusVolume = I := ⟨_, rfl⟩
  obtain ⟨J, hJ_def⟩ :
      ∃ J : ℝ, ∫ x, ‖∇ (fun x' => u x' ^ (-p₀ / 2)) x‖ ^ 2 ∂torusVolume = J := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [← hI_def]
    exact integral_nonneg fun x => sq_nonneg _
  have hfI : torusL2Norm (fun x => u x ^ (-p₀ / 2)) = ENNReal.ofReal (Real.sqrt I) := by
    rw [torusL2Norm_eq_ofReal_sqrt hf.continuous, ← hI_def]
    simp only [Real.norm_eq_abs, sq_abs]
  have hfJ : torusL2Norm (∇ fun x => u x ^ (-p₀ / 2)) = ENNReal.ofReal (Real.sqrt J) := by
    rw [torusL2Norm_eq_ofReal_sqrt (continuous_gradient hf), hJ_def]
  -- the anchored Poincaré inequality: `√I ≤ C_A (√J + √2)`
  have hP : Real.sqrt I ≤ CA * (Real.sqrt J + Real.sqrt 2) := by
    have h := hCA _ hf _ hE hmE
    rw [hfI, hfJ] at h
    have h' : ENNReal.ofReal (Real.sqrt I) ≤
        ENNReal.ofReal (CA * (Real.sqrt J + Real.sqrt 2)) := by
      calc ENNReal.ofReal (Real.sqrt I)
          ≤ CA * (ENNReal.ofReal (Real.sqrt J) + eLpNorm (fun x => u x ^ (-p₀ / 2)) 2
              (torusVolume.restrict {x | 1 / 2 ≤ u x})) := h
        _ ≤ CA * (ENNReal.ofReal (Real.sqrt J) + ENNReal.ofReal (Real.sqrt 2)) := by gcongr
        _ = ENNReal.ofReal (CA * (Real.sqrt J + Real.sqrt 2)) := by
          rw [ENNReal.ofReal_mul hCA0,
            ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
            ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'
  -- the energy inequality: `√J ≤ (C_N p₀)^{1/2} √I`
  have hG : Real.sqrt J ≤ Real.sqrt (CN * p₀) * Real.sqrt I := by
    have h := hCN ε hε u hu p₀ hp₀
    rw [hI_def, hJ_def] at h
    rw [← Real.sqrt_mul (mul_nonneg hCN0 hp₀.le)]
    exact Real.sqrt_le_sqrt h
  -- absorbing: `√I ≤ 2 √2 C_A`, so `I ≤ 8 C_A²`
  have hA : Real.sqrt I ≤ 2 * (CA * Real.sqrt 2) := by
    have h1 : (CA : ℝ) * Real.sqrt J ≤ CA * Real.sqrt (CN * p₀) * Real.sqrt I := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hG hCA0
    have h2 : (CA : ℝ) * Real.sqrt (CN * p₀) * Real.sqrt I ≤ 1 / 2 * Real.sqrt I :=
      mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)
    have h3 : Real.sqrt I ≤ CA * Real.sqrt J + CA * Real.sqrt 2 := by
      rw [← mul_add]
      exact hP
    linarith
  have hI : I ≤ 8 * (CA : ℝ) ^ 2 := by
    calc I = Real.sqrt I ^ 2 := (Real.sq_sqrt hI0).symm
      _ ≤ (2 * (CA * Real.sqrt 2)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      _ = 8 * (CA : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
          ring
  -- `‖u⁻¹‖_{L^{p₀}} = (∫ u^{−p₀})^{1/p₀} = I^{1/p₀}`
  have hinv : Continuous fun x => (u x)⁻¹ := hcont.inv₀ fun x => (hpos x).ne'
  have hmem : MemLp (fun x => (u x)⁻¹) (ENNReal.ofReal p₀) torusVolume :=
    (memLp_torus_of_continuous hinv).mono_exponent
      ((ENNReal.ofReal_le_ofReal (hp₀1.trans one_le_two)).trans_eq (ENNReal.ofReal_ofNat 2))
  have hfun : ∀ x, ‖(u x)⁻¹‖ ^ p₀ = (u x ^ (-p₀ / 2)) ^ 2 := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos x)), Real.inv_rpow (hpos x).le,
      ← Real.rpow_neg (hpos x).le, ← Real.rpow_mul_natCast (hpos x).le]
    congr 1
    push_cast
    ring
  rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.le]
  simp only [hfun]
  rw [hI_def]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hI0 hI (inv_nonneg.2 hp₀.le))

end StationaryKFP
