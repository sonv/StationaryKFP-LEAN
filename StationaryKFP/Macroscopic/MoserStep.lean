/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.SobolevEmbedding
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.PowerEnergy
import StationaryKFP.Torus.H1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The one-step gains of the Moser iterations

The one-step gains of Steps 3 and 5 of the proof of `thm:stationary-bounds`
(`main-ndim-projection.tex`, commit `1f1676f`): the gain of the positive
Moser iteration (graph node `thm:stationary-bounds#positive-moser`, l.1819–1825) and the gain of
the negative Moser iteration (graph node `thm:stationary-bounds#negative-moser`, l.1946–1953).
For `n ≥ 2`, smooth periodic `b` with `∇ₓ·b = 0` and `μ` the Sobolev exponent of `eq:mu-def`,
this module proves:
* `exists_eLpNorm_mul_sobolevExponent_le`: there is `C_b ≥ 1`, depending only on `n` and `b`, with
  `‖u‖_{L^{pμ}} ≤ (C_b (p + 1))^{1/p} ‖u‖_{Lᵖ}` for every `ε > 0`, every normalized smooth
  solution `u` of `eq:stationary-approx` (l.228–231) and every `p > 1`;
* `exists_eLpNorm_inv_mul_sobolevExponent_le`: there is `C_b ≥ 1`, depending only on `n` and `b`,
  with `‖u⁻¹‖_{L^{pμ}} ≤ (C_b (p + 1))^{1/p} ‖u⁻¹‖_{Lᵖ}` for every `ε > 0`, every such `u` and
  every `p > 0`.
The norms are `‖g‖_{Lᵖ} = eLpNorm g (ENNReal.ofReal p) torusVolume` in `ℝ≥0∞`. The constants are
chosen before `ε`, `u` and `p`; the source states the gains for `0 < ε ≤ 1`, but they hold for
every `ε > 0`.

The route is the source's ("Applying `eq:sobolev-chi` to `f = u^{p/2}`", l.1819, and "to
`f = u^{−p/2}`", l.1947). Let `g = u` and `p > 1`, or `g = u⁻¹` and `p > 0`, and let
`f = g^{p/2}`, so `f = u^{p/2}` or `f = u^{−p/2}`. Then `f` is `C¹` and periodic
(`IsCorrectedStationaryDensity.contDiff_comp`, since `s ↦ s^{±p/2}` is smooth on `(0, ∞)`), so the
Sobolev embedding `eq:sobolev-chi`, `exists_eLpNorm_sq_le_sobolev` (graph node
`ext:sobolev-embedding-torus`, proved for every `C¹` periodic function; it needs `n ≥ 2`),
gives `‖f‖²_{L^{2μ}} ≤ C_n (‖∇ₓf‖²_{L²} + ‖f‖²_{L²})`. The energy inequalities
`exists_integral_norm_gradient_rpow_sq_le` (`eq:positive-power-energy`, l.1808–1818) and
`exists_integral_norm_gradient_rpow_neg_sq_le` (`eq:negative-power-energy`, l.1915–1926) give
`‖∇ₓf‖²_{L²} ≤ C p ‖f‖²_{L²}`. Since `|g|^{p/2} = f`, `eLpNorm_norm_rpow` gives
`‖f‖_{L^{2μ}} = ‖g‖^{p/2}_{L^{pμ}}` and `‖f‖_{L²} = ‖g‖^{p/2}_{Lᵖ}`, so
`‖g‖ᵖ_{L^{pμ}} ≤ C_n (C p + 1) ‖g‖ᵖ_{Lᵖ} ≤ C_b (p + 1) ‖g‖ᵖ_{Lᵖ}` with
`C_b = max (C_n max C 1) 1`, and the `p`-th root gives the gain.

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity, which puts the values of `u` in the
domain `(0, ∞)` of the powers and gives `|u| = u` and `|u⁻¹|^{p/2} = u^{−p/2}`, is the proved
`IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem, the strong
maximum principle, elliptic regularity, or the existence or uniqueness of the solution: the
solution `u` is given.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ### `L²` norms of continuous functions on the torus -/

/-- `‖g‖_{L²(𝕋ⁿ)} = (∫_{𝕋ⁿ} |g|² dx)^{1/2}` for a continuous `g`. -/
private theorem torusL2Norm_eq_ofReal_sqrt_of_continuous {F : Type*} [NormedAddCommGroup F]
    {g : Vec n → F} (hg : Continuous g) :
    torusL2Norm g = ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume)) := by
  change eLpNorm g 2 torusVolume = _
  rw [(memLp_torus_of_continuous hg).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

/-- `‖g‖²_{L²(𝕋ⁿ)} = ∫_{𝕋ⁿ} |g|² dx` for a continuous `g`. -/
private theorem torusL2Norm_sq_eq_ofReal_of_continuous {F : Type*} [NormedAddCommGroup F]
    {g : Vec n → F} (hg : Continuous g) :
    torusL2Norm g ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂torusVolume) := by
  rw [torusL2Norm_eq_ofReal_sqrt_of_continuous hg, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

/-! ### The one-step gain from an energy bound -/

/-- `(x^{p/2})² = xᵖ` in `ℝ≥0∞`. -/
private theorem sq_rpow_div_two (x : ℝ≥0∞) (p : ℝ) : (x ^ (p / 2)) ^ 2 = x ^ p := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, div_mul_cancel₀ p two_ne_zero]

/-- `C_n (C p + 1) ≤ max (C_n max C 1) 1 (p + 1)` for `C_n ≥ 0` and `p ≥ 0`. -/
private theorem mul_mul_add_one_le_max {Cn C p : ℝ} (hCn : 0 ≤ Cn) (hp : 0 ≤ p) :
    Cn * (C * p + 1) ≤ max (Cn * max C 1) 1 * (p + 1) := by
  have h1 : C * p ≤ max C 1 * p := mul_le_mul_of_nonneg_right (le_max_left C 1) hp
  have h2 : (1 : ℝ) ≤ max C 1 := le_max_right C 1
  have h3 : C * p + 1 ≤ max C 1 * (p + 1) := by linarith
  calc Cn * (C * p + 1) ≤ Cn * (max C 1 * (p + 1)) := mul_le_mul_of_nonneg_left h3 hCn
    _ = Cn * max C 1 * (p + 1) := by ring
    _ ≤ max (Cn * max C 1) 1 * (p + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

/-- **The one-step gain from an energy bound.** Let `p > 0`, let `g` be continuous and let
`f = |g|^{p/2}` be `C¹`. If `f` satisfies the Sobolev inequality
`‖f‖²_{L^{2μ}} ≤ C_n (‖∇f‖²_{L²} + ‖f‖²_{L²})` and the energy bound `‖∇f‖²_{L²} ≤ C p ‖f‖²_{L²}`
with `C ≥ 0`, then `‖g‖_{L^{pμ}} ≤ (C_b (p + 1))^{1/p} ‖g‖_{Lᵖ}` with
`C_b = max (C_n max C 1) 1`. -/
private theorem eLpNorm_mul_sobolevExponent_le_of_energy (hμ : 0 < sobolevExponent n)
    {Cn : ℝ≥0} {C : ℝ} (hC : 0 ≤ C) {p : ℝ} (hp : 0 < p) {g f : Vec n → ℝ}
    (hg : Continuous g) (hfg : ∀ x, ‖g x‖ ^ (p / 2) = f x) (hf : ContDiff ℝ 1 f)
    (hsob : eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ^ 2 ≤
      (Cn : ℝ≥0∞) * (torusL2Norm (∇ f) ^ 2 + torusL2Norm f ^ 2))
    (henergy : ∫ x, ‖∇ f x‖ ^ 2 ∂torusVolume ≤ C * p * ∫ x, f x ^ 2 ∂torusVolume) :
    eLpNorm g (ENNReal.ofReal (p * sobolevExponent n)) torusVolume ≤
      ENNReal.ofReal ((max ((Cn : ℝ) * max C 1) 1 * (p + 1)) ^ p⁻¹) *
        eLpNorm g (ENNReal.ofReal p) torusVolume := by
  set A := eLpNorm g (ENNReal.ofReal (p * sobolevExponent n)) torusVolume
  set B := eLpNorm g (ENNReal.ofReal p) torusVolume
  set K : ℝ := max ((Cn : ℝ) * max C 1) 1 * (p + 1)
  have hK0 : 0 ≤ K := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (by linarith)
  have hp2 : 0 < p / 2 := half_pos hp
  have hpinv : 0 ≤ p⁻¹ := inv_nonneg.2 hp.le
  have hnorm : (fun x => ‖g x‖ ^ (p / 2)) = f := funext hfg
  -- `‖f‖_{L^{2μ}} = ‖g‖^{p/2}_{L^{pμ}}` and `‖f‖_{L²} = ‖g‖^{p/2}_{Lᵖ}`
  have hA : eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume = A ^ (p / 2) := by
    have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (2 * sobolevExponent n))
      (μ := torusVolume) g hg.aestronglyMeasurable hp2
    rwa [hnorm, ← ENNReal.ofReal_mul (mul_pos two_pos hμ).le,
      show 2 * sobolevExponent n * (p / 2) = p * sobolevExponent n by ring] at h
  have hB : torusL2Norm f = B ^ (p / 2) := by
    have h := eLpNorm_norm_rpow (p := 2) (μ := torusVolume) g hg.aestronglyMeasurable hp2
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (p / 2) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      ring
    rw [hnorm, h2] at h
    exact h
  -- the energy bound in `ℝ≥0∞`: `‖∇f‖²_{L²} ≤ C p ‖f‖²_{L²}`
  have hG : torusL2Norm (∇ f) ^ 2 ≤ ENNReal.ofReal (C * p) * torusL2Norm f ^ 2 := by
    rw [torusL2Norm_sq_eq_ofReal_of_continuous (continuous_gradient hf),
      torusL2Norm_sq_eq_ofReal_of_continuous hf.continuous,
      ← ENNReal.ofReal_mul (mul_nonneg hC hp.le)]
    refine ENNReal.ofReal_le_ofReal (henergy.trans_eq ?_)
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, sq_abs])
  -- the constant: `C_n (C p + 1) ≤ K`
  have hK : (Cn : ℝ≥0∞) * (ENNReal.ofReal (C * p) + 1) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg hC hp.le) zero_le_one,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cn.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_mul_add_one_le_max Cn.coe_nonneg hp.le)
  -- the Sobolev embedding and the energy bound: `‖g‖ᵖ_{L^{pμ}} ≤ K ‖g‖ᵖ_{Lᵖ}`
  have hpow : A ^ p ≤ ENNReal.ofReal K * B ^ p := by
    calc A ^ p = eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ^ 2 := by
          rw [hA, sq_rpow_div_two]
      _ ≤ (Cn : ℝ≥0∞) * (torusL2Norm (∇ f) ^ 2 + torusL2Norm f ^ 2) := hsob
      _ ≤ (Cn : ℝ≥0∞) * (ENNReal.ofReal (C * p) * torusL2Norm f ^ 2 + torusL2Norm f ^ 2) := by
          gcongr
      _ = (Cn : ℝ≥0∞) * (ENNReal.ofReal (C * p) + 1) * torusL2Norm f ^ 2 := by ring
      _ ≤ ENNReal.ofReal K * torusL2Norm f ^ 2 := by gcongr
      _ = ENNReal.ofReal K * B ^ p := by rw [hB, sq_rpow_div_two]
  -- the `p`-th root
  calc A = (A ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp.ne' A).symm
    _ ≤ (ENNReal.ofReal K * B ^ p) ^ p⁻¹ := ENNReal.rpow_le_rpow hpow hpinv
    _ = ENNReal.ofReal K ^ p⁻¹ * (B ^ p) ^ p⁻¹ := ENNReal.mul_rpow_of_nonneg _ _ hpinv
    _ = ENNReal.ofReal (K ^ p⁻¹) * B := by
        rw [ENNReal.ofReal_rpow_of_nonneg hK0 hpinv, ENNReal.rpow_rpow_inv hp.ne']

/-! ### The one-step gains -/

/-- **The one-step gain of the positive iteration** (graph node
`thm:stationary-bounds#positive-moser`, Step 3, l.1819–1825): for `n ≥ 2` there is `C_b ≥ 1`,
depending only on `n` and `b`, such that `‖u‖_{L^{pμ}} ≤ (C_b (p + 1))^{1/p} ‖u‖_{Lᵖ}` for every
`ε > 0`, every normalized smooth solution `u` of `eq:stationary-approx` and every `p > 1`, where
`μ` is the Sobolev exponent of `eq:mu-def`. -/
theorem exists_eLpNorm_mul_sobolevExponent_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ p : ℝ, 1 < p →
        eLpNorm u (ENNReal.ofReal (p * sobolevExponent n)) torusVolume ≤
          ENNReal.ofReal ((C * (p + 1)) ^ p⁻¹) * eLpNorm u (ENNReal.ofReal p) torusVolume := by
  obtain ⟨Cn, hCn⟩ := exists_eLpNorm_sq_le_sobolev hn
  obtain ⟨CP, hCP, hE⟩ := exists_integral_norm_gradient_rpow_sq_le hb hb_per hb_div
  have hμ : 0 < sobolevExponent n := zero_lt_one.trans (one_lt_sobolevExponent hn)
  refine ⟨max ((Cn : ℝ) * max CP 1) 1, le_max_right _ _, fun ε hε u hu p hp => ?_⟩
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hp0 : 0 < p := zero_lt_one.trans hp
  -- `f = u^{p/2}` is `C¹` and periodic
  have hΦ : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (p / 2)) (Set.Ioi 0) := fun s hs =>
    (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.1 hs).ne').contDiffWithinAt
  obtain ⟨hf, hf_per⟩ := hu.contDiff_comp hb hb_per hε (k := 1) hΦ
  -- the energy inequality `eq:positive-power-energy`, with `uᵖ = (u^{p/2})²`
  have henergy : ∫ x, ‖∇ (fun x' => u x' ^ (p / 2)) x‖ ^ 2 ∂torusVolume ≤
      CP * p * ∫ x, (u x ^ (p / 2)) ^ 2 ∂torusVolume := by
    refine (hE ε hε u hu p hp).trans_eq ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show u x ^ p = (u x ^ (p / 2)) ^ 2
    rw [← Real.rpow_mul_natCast (hpos x).le]
    congr 1
    push_cast
    ring
  exact eLpNorm_mul_sobolevExponent_le_of_energy hμ hCP hp0 hu.1.continuous
    (f := fun x => u x ^ (p / 2)) (fun x => by rw [Real.norm_eq_abs, abs_of_pos (hpos x)]) hf
    (hCn _ hf hf_per) henergy

/-- **The one-step gain of the negative iteration** (graph node
`thm:stationary-bounds#negative-moser`, Step 5, l.1946–1953): for `n ≥ 2` there is `C_b ≥ 1`,
depending only on `n` and `b`, such that `‖u⁻¹‖_{L^{pμ}} ≤ (C_b (p + 1))^{1/p} ‖u⁻¹‖_{Lᵖ}` for every
`ε > 0`, every normalized smooth solution `u` of `eq:stationary-approx` and every `p > 0`. -/
theorem exists_eLpNorm_inv_mul_sobolevExponent_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ p : ℝ, 0 < p →
        eLpNorm (fun x => (u x)⁻¹) (ENNReal.ofReal (p * sobolevExponent n)) torusVolume ≤
          ENNReal.ofReal ((C * (p + 1)) ^ p⁻¹) *
            eLpNorm (fun x => (u x)⁻¹) (ENNReal.ofReal p) torusVolume := by
  obtain ⟨Cn, hCn⟩ := exists_eLpNorm_sq_le_sobolev hn
  obtain ⟨CN, hCN, hE⟩ := exists_integral_norm_gradient_rpow_neg_sq_le hb hb_per hb_div
  have hμ : 0 < sobolevExponent n := zero_lt_one.trans (one_lt_sobolevExponent hn)
  refine ⟨max ((Cn : ℝ) * max CN 1) 1, le_max_right _ _, fun ε hε u hu p hp => ?_⟩
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  -- `f = u^{−p/2}` is `C¹` and periodic
  have hΦ : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (-p / 2)) (Set.Ioi 0) := fun s hs =>
    (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.1 hs).ne').contDiffWithinAt
  obtain ⟨hf, hf_per⟩ := hu.contDiff_comp hb hb_per hε (k := 1) hΦ
  -- `|u⁻¹|^{p/2} = u^{−p/2}`
  have hfg : ∀ x, ‖(u x)⁻¹‖ ^ (p / 2) = u x ^ (-p / 2) := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos x)), Real.inv_rpow (hpos x).le,
      ← Real.rpow_neg (hpos x).le, neg_div]
  exact eLpNorm_mul_sobolevExponent_le_of_energy hμ hCN hp
    (hu.1.continuous.inv₀ fun x => (hpos x).ne') (f := fun x => u x ^ (-p / 2)) hfg hf
    (hCn _ hf hf_per) (hE ε hε u hu p hp)

end StationaryKFP
