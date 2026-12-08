/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.TestedEquation
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Energy inequalities for the powers of the stationary density

Steps 3 and 4 of the proof of `thm:stationary-bounds` in `main-ndim-projection.tex` (commit
`1f1676f`), up to the Moser iterations: the energy inequalities for the
positive powers (graph node `eq:positive-power-energy`, l.1790–1818) and for the negative powers
(graph node `eq:negative-power-energy`, l.1895–1926) of the normalized solution `u = u_ε` of
`eq:stationary-approx` (l.228–231). Both follow from one identity, which holds for every real
exponent. For smooth periodic `b` with `∇ₓ·b = 0`, `ε > 0` and a normalized smooth solution `u`,
with `c = (D_x b) b`, this module proves:
* `IsCorrectedStationaryDensity.integral_norm_gradient_rpow_sq_eq`: the power identity
  `‖∇ₓ u^{p/2}‖²_{L²} = (p/4) ∫_{𝕋ⁿ} (∇ₓ·c) uᵖ dx` for every real `p`;
* `IsCorrectedStationaryDensity.integral_norm_gradient_rpow_sq_le` and
  `exists_integral_norm_gradient_rpow_sq_le`: `eq:positive-power-energy`,
  `‖∇ₓ u^{p/2}‖²_{L²} ≤ (p/4) ‖∇ₓ·c‖_{L^∞} ‖u‖ᵖ_{Lᵖ} ≤ C_b p ‖u‖ᵖ_{Lᵖ}` for every `p > 1`;
* `IsCorrectedStationaryDensity.integral_norm_gradient_rpow_neg_sq_le` and
  `exists_integral_norm_gradient_rpow_neg_sq_le`: `eq:negative-power-energy`, with
  `f = u^{−p/2}`, `‖∇ₓ f‖²_{L²} ≤ (p/4) ‖∇ₓ·c‖_{L^∞} ‖f‖²_{L²} ≤ C_b p ‖f‖²_{L²}` for every
  `p > 0`.

The constant is `C_b = ‖∇ₓ·c‖_{L^∞}/4`, chosen before `ε`, `u` and `p`, so it depends only on
`b`. The source states the two nodes for `0 < ε ≤ 1`; they hold for every `ε > 0`.

The identity is the source's computation (l.1791–1807 and l.1896–1914), for one real exponent `p`
at a time. For `p ∉ {0, 1}`, testing the equation against `Φ'(u)` with `Φ(s) = sᵖ` (a constant
multiple of the source's `Φ(s) = sᵖ/p` at the exponent `p`, and of its `Φ(s) = −s^{−p}/p` at the
exponent `−p`), the tested equation
`IsCorrectedStationaryDensity.integral_deriv_mul_diffusionOperator_eq_zero` (which removes the
transport term by `eq:drift-cancellation`) gives
`∫ u^{p−2} (|∇ₓu|² + u c·∇ₓu) dx = 0`, since `Φ''(s) = p (p − 1) s^{p−2}` and `p (p − 1) ≠ 0`; at
`p = 1` the same follows from `Φ(s) = s log s`, with `Φ''(s) = s⁻¹`. The integration by parts on
`𝕋ⁿ` (`integral_mul_divergence_eq_neg_integral_inner_gradient`) with `φ = uᵖ` and `F = c` gives
`∫ uᵖ ∇ₓ·c dx = −p ∫ u^{p−1} c·∇ₓu dx`, and the chain rule gives
`|∇ₓ u^{p/2}|² = (p²/4) u^{p−2} |∇ₓu|²`. These three prove the identity for `p ≠ 0`; at `p = 0`
both sides vanish. For the inequalities, `∇ₓ·c` is continuous and periodic, so its essential
supremum `‖∇ₓ·c‖_{L^∞}` over the cell is finite and bounds `|∇ₓ·c|` almost everywhere. At an
exponent `p > 1` the factor `p/4` is positive; at the exponent `−p < 0` the identity reads
`‖∇ₓ f‖²_{L²} = (p/4) ∫ (−∇ₓ·c) u^{−p} dx`, with `u^{−p} = f²`.

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity, which makes every real power of `u`
smooth and periodic, is the proved `IsCorrectedStationaryDensity.pos` (the Kato–Hopf route).
Nothing here assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity,
or the existence or uniqueness of the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Functions on the torus -/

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

/-- The divergence of a periodic vector field is periodic. -/
private theorem isPeriodic_divergence_of_isPeriodic {F : Vec n → Vec n} (hF : IsPeriodic F) :
    IsPeriodic (divergence F) := fun z x => by
  show ∑ i, fderiv ℝ F (x + latticeVec z) (EuclideanSpace.single i 1) i =
    ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  rw [isPeriodic_fderiv hF z x]

/-- `|∇ₓ·c| ≤ ‖∇ₓ·c‖_{L^∞}` almost everywhere on the cell, for smooth periodic `b` and
`c = (D_x b) b`: the essential supremum is finite, since `∇ₓ·c` is continuous and periodic. -/
private theorem ae_abs_divergence_acceleration_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∀ᵐ x ∂torusVolume, |divergence (acceleration b) x| ≤
      (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal := by
  have hcont : Continuous (divergence (acceleration b)) :=
    continuous_divergence_of_contDiff ((contDiff_acceleration hb).of_le (by simp))
  have hfin : eLpNorm (divergence (acceleration b)) ∞ torusVolume ≠ ⊤ :=
    ((isPeriodic_divergence_of_isPeriodic hb_per.isPeriodic_acceleration).memLp_top
      hcont).eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (μ := torusVolume) (f := divergence (acceleration b))]
    with x hx
  rw [← eLpNorm_exponent_top hcont.aestronglyMeasurable] at hx
  have h := ENNReal.toReal_mono hfin hx
  rwa [toReal_enorm, Real.norm_eq_abs] at h

/-! ### Real powers -/

/-- `(s^q)² = s^{2q}` for `s > 0`. -/
private theorem sq_rpow_eq_rpow_two_mul {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (s ^ q) ^ 2 = s ^ (2 * q) := by
  rw [← Real.rpow_mul_natCast hs.le]
  congr 1
  push_cast
  ring

/-- The chain rule for a real power: `∇ₓ(u^q) = q u^{q−1} ∇ₓu` at a point where `u > 0`. -/
private theorem gradient_rpow_eq {u : Vec n → ℝ} {x : Vec n} (hu : DifferentiableAt ℝ u x)
    (hx : 0 < u x) (q : ℝ) :
    ∇ (fun x' => u x' ^ q) x = (q * u x ^ (q - 1)) • ∇ u x := by
  have h := gradient_comp (Φ := fun s : ℝ => s ^ q)
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt hu
  rwa [Real.deriv_rpow_const] at h

/-- `|∇ₓ(u^{p/2})|² = (p²/4) u^{p−2} |∇ₓu|²` at a point where `u > 0`. -/
private theorem norm_gradient_rpow_half_sq {u : Vec n → ℝ} {x : Vec n}
    (hu : DifferentiableAt ℝ u x) (hx : 0 < u x) (p : ℝ) :
    ‖∇ (fun x' => u x' ^ (p / 2)) x‖ ^ 2 = p ^ 2 / 4 * (u x ^ (p - 2) * ‖∇ u x‖ ^ 2) := by
  rw [gradient_rpow_eq hu hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
    sq_rpow_eq_rpow_two_mul hx, show 2 * (p / 2 - 1) = p - 2 by ring]
  ring

/-! ### The tested equation with `Φ''(s) = s^{p−2}` -/

/-- For `ε > 0`, a normalized smooth solution `u` of `eq:stationary-approx` and every real
`p ≠ 0`, `∫_{𝕋ⁿ} u^{p−2} (|∇ₓu|² + u c·∇ₓu) dx = 0`: the tested equation with `Φ(s) = sᵖ`
(`Φ'' = p (p − 1) s^{p−2}`) if `p ≠ 1`, and with `Φ(s) = s log s` (`Φ'' = s⁻¹`) if `p = 1`. -/
private theorem IsCorrectedStationaryDensity.integral_rpow_sub_two_mul_eq_zero
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {p : ℝ} (hp : p ≠ 0) :
    ∫ x, u x ^ (p - 2) * (‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫) ∂torusVolume = 0 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · -- `p = 1`: `Φ(s) = s log s`, with `Φ''(s) = s⁻¹ = s^{1−2}`
    have hΦ : ContDiffOn ℝ 2 (fun s : ℝ => s * Real.log s) (Set.Ioi 0) :=
      contDiffOn_id.mul (Real.contDiffOn_log.mono fun s hs => (Set.mem_Ioi.1 hs).ne')
    have h := (hu.integral_deriv_mul_diffusionOperator_eq_zero hb hb_per hb_div hε hΦ).2
    have h2 : ∀ s : ℝ, deriv (deriv fun s : ℝ => s * Real.log s) s = s ^ ((1 : ℝ) - 2) :=
      fun s => by
        rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
        exact Real.deriv2_mul_log s
    simp only [h2] at h
    exact h
  · -- `p ∉ {0, 1}`: `Φ(s) = sᵖ`, with `Φ''(s) = p (p − 1) s^{p−2}`
    have hΦ : ContDiffOn ℝ 2 (fun s : ℝ => s ^ p) (Set.Ioi 0) := fun s hs =>
      (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.1 hs).ne').contDiffWithinAt
    have h := (hu.integral_deriv_mul_diffusionOperator_eq_zero hb hb_per hb_div hε hΦ).2
    have h2 : ∀ s : ℝ, deriv (deriv fun s : ℝ => s ^ p) s = p * (p - 1) * s ^ (p - 2) :=
      fun s => by
        rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const,
          show p - 1 - 1 = p - 2 by ring]
        ring
    have h' : p * (p - 1) * ∫ x, u x ^ (p - 2) *
        (‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫) ∂torusVolume = 0 := by
      rw [← integral_const_mul]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans h
      simp only [h2]
      ring
    exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero hp (sub_ne_zero.2 hp1))

/-! ### The power identity -/

/-- **The power identity** (graph nodes `eq:positive-power-energy` and `eq:negative-power-energy`,
Steps 3 and 4 of the proof of `thm:stationary-bounds`, `main-ndim-projection.tex` l.1790–1818 and
l.1895–1926): for smooth periodic `b` with `∇ₓ·b = 0`, `ε > 0`, a normalized smooth solution `u`
of `eq:stationary-approx` and every real `p`,
`‖∇ₓ u^{p/2}‖²_{L²} = (p/4) ∫_{𝕋ⁿ} (∇ₓ·c) uᵖ dx`, where `c = (D_x b) b`. -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_rpow_sq_eq
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) (p : ℝ) :
    ∫ x, ‖∇ (fun x' => u x' ^ (p / 2)) x‖ ^ 2 ∂torusVolume =
      p / 4 * ∫ x, divergence (acceleration b) x * u x ^ p ∂torusVolume := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hus : ContDiff ℝ ∞ u := hu.1
  have hud : Differentiable ℝ u := hus.differentiable (by simp)
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hgu : Continuous (∇ u) := continuous_gradient (hus.of_le (by simp))
  have hrpow : ∀ q : ℝ, Continuous fun x => u x ^ q := fun q =>
    hus.continuous.rpow_const fun x => Or.inl (hpos x).ne'
  -- the left side: `|∇(u^{p/2})|² = (p²/4) u^{p−2} |∇u|²`
  have hL : ∫ x, ‖∇ (fun x' => u x' ^ (p / 2)) x‖ ^ 2 ∂torusVolume =
      p ^ 2 / 4 * ∫ x, u x ^ (p - 2) * ‖∇ u x‖ ^ 2 ∂torusVolume := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      norm_gradient_rpow_half_sq (hud x) (hpos x) p)
  -- the right side: integrating by parts with `φ = uᵖ` and `F = c`, `∇(uᵖ) = p u^{p−1} ∇u`
  have hR : ∫ x, divergence (acceleration b) x * u x ^ p ∂torusVolume =
      -(p * ∫ x, u x ^ (p - 1) * ⟪acceleration b x, ∇ u x⟫ ∂torusVolume) := by
    have hΦ : ContDiffOn ℝ 1 (fun s : ℝ => s ^ p) (Set.Ioi 0) := fun s hs =>
      (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.1 hs).ne').contDiffWithinAt
    obtain ⟨hφ, hφ_per⟩ := hu.contDiff_comp hb hb_per hε (k := 1) hΦ
    have h := integral_mul_divergence_eq_neg_integral_inner_gradient hφ hφ_per
      (hc.of_le (by simp)) hb_per.isPeriodic_acceleration
    rw [← integral_const_mul]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)).trans
      (h.trans (congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))))
    dsimp only
    rw [gradient_rpow_eq (hud x) (hpos x), real_inner_smul_right]
    ring
  -- the tested equation: `∫ u^{p−2} |∇u|² + ∫ u^{p−1} c·∇u = 0` for `p ≠ 0`
  rw [hL, hR]
  rcases eq_or_ne p 0 with rfl | hp
  · ring
  have hK := hu.integral_rpow_sub_two_mul_eq_zero hb hb_per hb_div hε hp
  have hsplit : ∀ x, u x ^ (p - 2) * (‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫) =
      u x ^ (p - 2) * ‖∇ u x‖ ^ 2 + u x ^ (p - 1) * ⟪acceleration b x, ∇ u x⟫ := fun x => by
    rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one (hpos x).ne']
    ring
  simp only [hsplit] at hK
  rw [integral_add (integrable_torus_of_continuous ((hrpow _).fun_mul (hgu.norm.fun_pow 2)))
    (integrable_torus_of_continuous ((hrpow _).fun_mul (hc.continuous.inner hgu)))] at hK
  linear_combination (p ^ 2 / 4) * hK

/-! ### The energy inequalities -/

/-- **The energy inequality for positive powers** `eq:positive-power-energy`, first inequality
(`main-ndim-projection.tex` l.1808–1818, proof l.1790–1807): for smooth periodic `b` with
`∇ₓ·b = 0`, `ε > 0`, a normalized smooth solution `u` of `eq:stationary-approx` and `p > 1`,
`‖∇ₓ u^{p/2}‖²_{L²} ≤ (p/4) ‖∇ₓ·c‖_{L^∞} ‖u‖ᵖ_{Lᵖ}`, where `‖∇ₓ·c‖_{L^∞}` is the essential
supremum of `|∇ₓ·c|` over the cell. -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_rpow_sq_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {p : ℝ} (hp : 1 < p) :
    ∫ x, ‖∇ (fun x' => u x' ^ (p / 2)) x‖ ^ 2 ∂torusVolume ≤
      p / 4 * (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal *
        ∫ x, u x ^ p ∂torusVolume := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hcont : Continuous (divergence (acceleration b)) :=
    continuous_divergence_of_contDiff ((contDiff_acceleration hb).of_le (by simp))
  have hup : Continuous fun x => u x ^ p :=
    hu.1.continuous.rpow_const fun x => Or.inl (hpos x).ne'
  rw [hu.integral_norm_gradient_rpow_sq_eq hb hb_per hb_div hε p, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_torus_of_continuous (hcont.fun_mul hup))
    (integrable_torus_of_continuous (continuous_const.fun_mul hup)) ?_
  filter_upwards [ae_abs_divergence_acceleration_le hb hb_per] with x hx
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (Real.rpow_nonneg (hpos x).le p)

/-- **The energy inequality for positive powers** `eq:positive-power-energy`
(`main-ndim-projection.tex` l.1808–1818): for smooth periodic `b` with `∇ₓ·b = 0` there is a
constant `C_b ≥ 0`, depending only on `b` (it is `‖∇ₓ·c‖_{L^∞}/4`), such that
`‖∇ₓ u^{p/2}‖²_{L²} ≤ C_b p ‖u‖ᵖ_{Lᵖ}` for every `ε > 0`, every normalized smooth solution `u` of
`eq:stationary-approx` and every `p > 1`. -/
theorem exists_integral_norm_gradient_rpow_sq_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ p : ℝ, 1 < p → ∫ x, ‖∇ (fun x' => u x' ^ (p / 2)) x‖ ^ 2 ∂torusVolume ≤
        C * p * ∫ x, u x ^ p ∂torusVolume := by
  refine ⟨(eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4,
    div_nonneg ENNReal.toReal_nonneg (by norm_num), fun ε hε u hu p hp => ?_⟩
  refine (hu.integral_norm_gradient_rpow_sq_le hb hb_per hb_div hε hp).trans_eq ?_
  ring

/-- **The energy inequality for negative powers** `eq:negative-power-energy`, first inequality
(`main-ndim-projection.tex` l.1915–1926, proof l.1895–1914): for smooth periodic `b` with
`∇ₓ·b = 0`, `ε > 0`, a normalized smooth solution `u` of `eq:stationary-approx`, `p > 0` and
`f = u^{−p/2}`, `‖∇ₓ f‖²_{L²} ≤ (p/4) ‖∇ₓ·c‖_{L^∞} ‖f‖²_{L²}`, where `‖∇ₓ·c‖_{L^∞}` is the
essential supremum of `|∇ₓ·c|` over the cell. -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_rpow_neg_sq_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {p : ℝ} (hp : 0 < p) :
    ∫ x, ‖∇ (fun x' => u x' ^ (-p / 2)) x‖ ^ 2 ∂torusVolume ≤
      p / 4 * (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal *
        ∫ x, (u x ^ (-p / 2)) ^ 2 ∂torusVolume := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hcont : Continuous (divergence (acceleration b)) :=
    continuous_divergence_of_contDiff ((contDiff_acceleration hb).of_le (by simp))
  have hup : Continuous fun x => u x ^ (-p) :=
    hu.1.continuous.rpow_const fun x => Or.inl (hpos x).ne'
  -- `f² = u^{−p}`
  have hsq : ∀ x, (u x ^ (-p / 2)) ^ 2 = u x ^ (-p) := fun x => by
    rw [sq_rpow_eq_rpow_two_mul (hpos x), show 2 * (-p / 2) = -p by ring]
  -- `−∫ (∇·c) u^{−p} ≤ ‖∇·c‖_{L^∞} ∫ u^{−p}`
  have hI : -∫ x, divergence (acceleration b) x * u x ^ (-p) ∂torusVolume ≤
      (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal *
        ∫ x, u x ^ (-p) ∂torusVolume := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono_ae (integrable_torus_of_continuous (hcont.fun_mul hup).fun_neg)
      (integrable_torus_of_continuous (continuous_const.fun_mul hup)) ?_
    filter_upwards [ae_abs_divergence_acceleration_le hb hb_per] with x hx
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hx) (Real.rpow_nonneg (hpos x).le _)
  -- the identity at the exponent `−p`
  rw [hu.integral_norm_gradient_rpow_sq_eq hb hb_per hb_div hε (-p)]
  simp only [hsq]
  calc -p / 4 * ∫ x, divergence (acceleration b) x * u x ^ (-p) ∂torusVolume
      = p / 4 * -∫ x, divergence (acceleration b) x * u x ^ (-p) ∂torusVolume := by ring
    _ ≤ p / 4 * ((eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal *
        ∫ x, u x ^ (-p) ∂torusVolume) := mul_le_mul_of_nonneg_left hI (by linarith)
    _ = p / 4 * (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal *
        ∫ x, u x ^ (-p) ∂torusVolume := by ring

/-- **The energy inequality for negative powers** `eq:negative-power-energy`
(`main-ndim-projection.tex` l.1915–1926): for smooth periodic `b` with `∇ₓ·b = 0` there is a
constant `C_b ≥ 0`, depending only on `b` (it is `‖∇ₓ·c‖_{L^∞}/4`), such that, with
`f = u^{−p/2}`, `‖∇ₓ f‖²_{L²} ≤ C_b p ‖f‖²_{L²}` for every `ε > 0`, every normalized smooth
solution `u` of `eq:stationary-approx` and every `p > 0`. -/
theorem exists_integral_norm_gradient_rpow_neg_sq_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ p : ℝ, 0 < p → ∫ x, ‖∇ (fun x' => u x' ^ (-p / 2)) x‖ ^ 2 ∂torusVolume ≤
        C * p * ∫ x, (u x ^ (-p / 2)) ^ 2 ∂torusVolume := by
  refine ⟨(eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4,
    div_nonneg ENNReal.toReal_nonneg (by norm_num), fun ε hε u hu p hp => ?_⟩
  refine (hu.integral_norm_gradient_rpow_neg_sq_le hb hb_per hb_div hε hp).trans_eq ?_
  ring

end StationaryKFP
