/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.SobolevEmbedding
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.FixedEpsRegularity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.TestedEquation
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The entropy bound for `√u` and the seed `eq:u-seed`

Step 2 of the proof of `thm:stationary-bounds` (`main-ndim-projection.tex`, commit `1f1676f`,
l.1738–1779), the graph node `thm:stationary-bounds#entropy-seed`: the
entropy bound `eq:entropy-sqrt-u` (l.1759–1769), the mass identity `‖√u‖_{L²} = 1` and the bound
`‖√u‖_{H¹} ≤ C_b` (l.1770–1771) and the seed `eq:u-seed` (l.1772–1779). For smooth periodic `b`
with `∇ₓ·b = 0`, `c = (D_x b) b`, `ε > 0` and a normalized smooth solution `u` of
`eq:stationary-approx` (l.228–231), this module proves:
* `IsCorrectedStationaryDensity.integral_norm_gradient_sqrt_sq_eq`: the identity
  `4 ‖∇ₓ√u‖²_{L²} = ∫_{𝕋ⁿ} (∇ₓ·c) u dx`;
* `IsCorrectedStationaryDensity.integral_norm_gradient_sqrt_sq_le`: the bound
  `4 ‖∇ₓ√u‖²_{L²} ≤ ‖∇ₓ·c‖_{L^∞}`;
* `IsCorrectedStationaryDensity.torusL2Norm_sqrt_eq_one`: `‖√u‖_{L²} = 1`;
* `exists_h1Norm_sqrt_le`: `‖√u‖_{H¹} ≤ C_b`, with `C_b` depending only on `b`;
* `exists_eLpNorm_sobolevExponent_le`: for `n ≥ 2`, `‖u‖_{L^μ} = ‖√u‖²_{L^{2μ}} ≤ C_b`, with
  `μ` the Sobolev exponent of `eq:mu-def` and `C_b` depending only on `n` and `b`.
The constants are chosen before `ε` and `u`, and the statements hold at every fixed `ε > 0` (the
source uses them for `0 < ε ≤ 1`). The norm `‖∇ₓ·c‖_{L^∞}` is the essential supremum
`(eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal` over the cell.

The route is the source's. Testing `eq:stationary-u` against `log u` (l.1739) is the tested
equation `IsCorrectedStationaryDensity.integral_deriv_mul_diffusionOperator_eq_zero` of
`StationaryKFP.Macroscopic.TestedEquation` with `Φ(s) = s log s − s` (l.1740–1741), for which
`Φ'(s) = log s` and `Φ''(s) = s⁻¹` on `(0, ∞)`: the transport term vanishes by
`eq:drift-cancellation`, and `∫ u⁻¹ (|∇ₓu|² + u c·∇ₓu) dx = 0`. The integration by parts
`integral_mul_divergence_eq_neg_integral_inner_gradient` of the same module, with `φ = u` and
`F = c`, gives `∫ (∇ₓ·c) u dx = −∫ c·∇ₓu dx` (l.1752–1756), and the chain rule at `u(x) > 0`,
`∇ₓ√u = (2√u)⁻¹ ∇ₓu`, gives `4 |∇ₓ√u|² = u⁻¹ |∇ₓu|²` (l.1744–1748). The norm `‖∇ₓ·c‖_{L^∞}` is
finite because `∇ₓ·c` is continuous and periodic (`IsPeriodic.memLp_top`), so
`∇ₓ·c ≤ ‖∇ₓ·c‖_{L^∞}` almost everywhere on the cell, and `u > 0` and `∫ u = 1` give the bound
(l.1763–1767). Since `(√u)² = u`, `‖√u‖²_{L²} = ∫ u = 1` (l.1770) and
`‖u‖_{L^μ} = ‖√u‖²_{L^{2μ}}` (`eLpNorm_norm_rpow`). Finally `√u` is `C¹` and periodic
(`IsCorrectedStationaryDensity.contDiff_comp`, with `√·` smooth on `(0, ∞)`), so the Sobolev
embedding `eq:sobolev-chi`, `exists_eLpNorm_sq_le_sobolev` (graph node
`ext:sobolev-embedding-torus`, proved for every `C¹` periodic function; it needs `n ≥ 2`),
applies to `f = √u` (l.1772): `‖√u‖²_{L^{2μ}} ≤ C_n (‖∇ₓ√u‖²_{L²} + ‖√u‖²_{L²})`.

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity, which puts the values of `u` in the
domain `(0, ∞)` of `Φ` and of `√·` and gives `(√u)² = u`, is the proved
`IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem, the strong
maximum principle, elliptic regularity, or the existence or uniqueness of the solution: the
solution `u` is given.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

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
private theorem isPeriodic_divergence {F : Vec n → Vec n} (hF : IsPeriodic F) :
    IsPeriodic (divergence F) := fun z x => by
  show ∑ i, fderiv ℝ F (x + latticeVec z) (EuclideanSpace.single i 1) i =
    ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  rw [isPeriodic_fderiv hF z x]

/-- `‖g‖_{L²(𝕋ⁿ)} = (∫_{𝕋ⁿ} |g|² dx)^{1/2}` for a continuous `g`. -/
private theorem torusL2Norm_eq_ofReal_sqrt {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hg : Continuous g) :
    torusL2Norm g = ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume)) := by
  change eLpNorm g 2 torusVolume = _
  rw [(memLp_torus_of_continuous hg).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

/-- `‖g‖²_{L²(𝕋ⁿ)} = ∫_{𝕋ⁿ} |g|² dx` for a continuous `g`. -/
private theorem torusL2Norm_sq_eq_ofReal {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hg : Continuous g) :
    torusL2Norm g ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂torusVolume) := by
  rw [torusL2Norm_eq_ofReal_sqrt hg, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

/-- `∇ₓ·c ≤ ‖∇ₓ·c‖_{L^∞}` almost everywhere on the cell, for smooth periodic `b`; the norm is
finite because `∇ₓ·c` is continuous and periodic. -/
private theorem ae_divergence_acceleration_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∀ᵐ x ∂torusVolume, divergence (acceleration b) x ≤
      (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal := by
  have hcont : Continuous (divergence (acceleration b)) :=
    continuous_divergence_of_contDiff ((contDiff_acceleration hb).of_le (by simp))
  have hfin : eLpNorm (divergence (acceleration b)) ∞ torusVolume ≠ (∞ : ℝ≥0∞) :=
    ((isPeriodic_divergence hb_per.isPeriodic_acceleration).memLp_top hcont).eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := divergence (acceleration b)) (μ := torusVolume)]
    with x hx
  rw [← eLpNorm_exponent_top hcont.aestronglyMeasurable] at hx
  have h := ENNReal.toReal_mono hfin hx
  rw [toReal_enorm, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-! ### The test function `Φ(s) = s log s − s` and the chain rule for `√u` -/

/-- `Φ(s) = s log s − s` is `C²` on `(0, ∞)`. -/
private theorem contDiffOn_entropy :
    ContDiffOn ℝ 2 (fun s : ℝ => s * Real.log s - s) (Set.Ioi 0) :=
  (contDiffOn_fun_id.mul (Real.contDiffOn_log.mono fun _ hs => (Set.mem_Ioi.1 hs).ne')).sub
    contDiffOn_fun_id

/-- `Φ'(s) = log s` for `s > 0`. -/
private theorem deriv_entropy {s : ℝ} (hs : 0 < s) :
    deriv (fun s : ℝ => s * Real.log s - s) s = Real.log s := by
  rw [(((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_log hs.ne')).fun_sub
    (hasDerivAt_id' s)).deriv, mul_inv_cancel₀ hs.ne']
  ring

/-- `Φ''(s) = s⁻¹` for `s > 0`: near `s`, `Φ'` is `log`. -/
private theorem deriv_deriv_entropy {s : ℝ} (hs : 0 < s) :
    deriv (deriv fun s : ℝ => s * Real.log s - s) s = s⁻¹ := by
  have h : (deriv fun s : ℝ => s * Real.log s - s) =ᶠ[nhds s] Real.log :=
    (eventually_gt_nhds hs).mono fun t ht => deriv_entropy ht
  rw [h.deriv_eq, Real.deriv_log]

/-- `√u` is `C¹` and periodic, since `√·` is smooth on `(0, ∞)` and `u > 0`. -/
private theorem contDiff_sqrt_comp {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    ContDiff ℝ 1 (fun x => Real.sqrt (u x)) ∧ IsPeriodic fun x => Real.sqrt (u x) :=
  hu.contDiff_comp hb hb_per hε (k := 1) (Φ := Real.sqrt) fun _ hs =>
    (Real.contDiffAt_sqrt (Set.mem_Ioi.1 hs).ne').contDiffWithinAt

/-- `4 |∇√u|² = u⁻¹ |∇u|²` at a point where `u > 0`, since `∇√u = (2√u)⁻¹ ∇u`. -/
private theorem four_mul_norm_gradient_sqrt_sq {u : Vec n → ℝ} {x : Vec n} (hux : 0 < u x)
    (hu : DifferentiableAt ℝ u x) :
    4 * ‖∇ (fun x' => Real.sqrt (u x')) x‖ ^ 2 = (u x)⁻¹ * ‖∇ u x‖ ^ 2 := by
  have hd := Real.hasDerivAt_sqrt hux.ne'
  rw [gradient_comp hd.differentiableAt hu, hd.deriv, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, div_pow, mul_pow, Real.sq_sqrt hux.le]
  ring

/-! ### Step 2 -/

/-- **The entropy identity** `eq:entropy-sqrt-u`, the equality (graph node
`thm:stationary-bounds#entropy-seed`, Step 2 of the proof of `thm:stationary-bounds`,
l.1738–1769): for `ε > 0` and a normalized smooth solution `u` of `eq:stationary-approx`,
`4 ‖∇ₓ√u‖²_{L²} = ∫_{𝕋ⁿ} (∇ₓ·c) u dx`. -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_sqrt_sq_eq
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    4 * ∫ x, ‖∇ (fun x' => Real.sqrt (u x')) x‖ ^ 2 ∂torusVolume =
      ∫ x, divergence (acceleration b) x * u x ∂torusVolume := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hc1 : ContDiff ℝ 1 (acceleration b) := (contDiff_acceleration hb).of_le (by simp)
  have hsq : ContDiff ℝ 1 fun x => Real.sqrt (u x) := (contDiff_sqrt_comp hb hb_per hε hu).1
  -- the tested equation with `Φ(s) = s log s − s`: `∫ u⁻¹ (|∇u|² + u c·∇u) = 0`
  have hT := (hu.integral_deriv_mul_diffusionOperator_eq_zero hb hb_per hb_div hε
    contDiffOn_entropy).2
  have hpt : ∀ x, deriv (deriv fun s : ℝ => s * Real.log s - s) (u x) *
      (‖∇ u x‖ ^ 2 + u x * ⟪acceleration b x, ∇ u x⟫) =
      4 * ‖∇ (fun x' => Real.sqrt (u x')) x‖ ^ 2 + ⟪acceleration b x, ∇ u x⟫ := fun x => by
    rw [deriv_deriv_entropy (hpos x), four_mul_norm_gradient_sqrt_sq (hpos x)
      (hu1.differentiable one_ne_zero x), mul_add, ← mul_assoc, inv_mul_cancel₀ (hpos x).ne',
      one_mul]
  simp only [hpt] at hT
  rw [integral_add
    (integrable_torus_of_continuous
      (continuous_const.fun_mul ((continuous_gradient hsq).norm.fun_pow 2)))
    (integrable_torus_of_continuous
      ((continuous_acceleration hb1).inner (continuous_gradient hu1))),
    integral_const_mul] at hT
  -- the integration by parts with `φ = u` and `F = c`: `∫ u ∇·c = −∫ c·∇u`
  have hIBP := integral_mul_divergence_eq_neg_integral_inner_gradient hu1 hu.2.1 hc1
    hb_per.isPeriodic_acceleration
  have hcomm : ∫ x, divergence (acceleration b) x * u x ∂torusVolume =
      ∫ x, u x * divergence (acceleration b) x ∂torusVolume :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  linarith

/-- **The entropy bound** `eq:entropy-sqrt-u` (graph node `thm:stationary-bounds#entropy-seed`,
l.1759–1769): for `ε > 0` and a normalized smooth solution `u` of `eq:stationary-approx`,
`4 ‖∇ₓ√u‖²_{L²} ≤ ‖∇ₓ·c‖_{L^∞}`, since `∫ u = 1`. -/
theorem IsCorrectedStationaryDensity.integral_norm_gradient_sqrt_sq_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    4 * ∫ x, ‖∇ (fun x' => Real.sqrt (u x')) x‖ ^ 2 ∂torusVolume ≤
      (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hcont : Continuous (divergence (acceleration b)) :=
    continuous_divergence_of_contDiff ((contDiff_acceleration hb).of_le (by simp))
  have hu_cont : Continuous u := hu.1.continuous
  rw [hu.integral_norm_gradient_sqrt_sq_eq hb hb_per hb_div hε]
  calc ∫ x, divergence (acceleration b) x * u x ∂torusVolume
      ≤ ∫ x, (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal * u x
          ∂torusVolume :=
        integral_mono_ae (integrable_torus_of_continuous (hcont.fun_mul hu_cont))
          (integrable_torus_of_continuous (continuous_const.fun_mul hu_cont))
          ((ae_divergence_acceleration_le hb hb_per).mono fun x hx =>
            mul_le_mul_of_nonneg_right hx (hpos x).le)
    _ = (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal := by
        rw [integral_const_mul, hu.2.2.2, mul_one]

/-- **The mass of `√u`** (graph node `thm:stationary-bounds#entropy-seed`, l.1770): for `ε > 0`
and a normalized smooth solution `u` of `eq:stationary-approx`,
`‖√u‖_{L²} = (∫_{𝕋ⁿ} u dx)^{1/2} = 1`. -/
theorem IsCorrectedStationaryDensity.torusL2Norm_sqrt_eq_one {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    torusL2Norm (fun x => Real.sqrt (u x)) = 1 := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hx : ∀ x, ‖Real.sqrt (u x)‖ ^ 2 = u x := fun x => by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hpos x).le]
  have h : ∫ x, ‖Real.sqrt (u x)‖ ^ 2 ∂torusVolume = 1 :=
    (integral_congr_ae (Filter.Eventually.of_forall hx)).trans hu.2.2.2
  rw [torusL2Norm_eq_ofReal_sqrt hu.1.continuous.sqrt, h, Real.sqrt_one, ENNReal.ofReal_one]

/-- For `ε > 0` and a normalized smooth solution `u` of `eq:stationary-approx`,
`‖√u‖²_{L²} + ‖∇ₓ√u‖²_{L²} ≤ 1 + ‖∇ₓ·c‖_{L^∞}/4`. -/
private theorem torusL2Norm_sqrt_sq_add_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε)
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) :
    torusL2Norm (fun x => Real.sqrt (u x)) ^ 2 + torusL2Norm (∇ fun x => Real.sqrt (u x)) ^ 2 ≤
      ENNReal.ofReal
        (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4) := by
  have hsq : ContDiff ℝ 1 fun x => Real.sqrt (u x) := (contDiff_sqrt_comp hb hb_per hε hu).1
  rw [hu.torusL2Norm_sqrt_eq_one hb hb_per hε, one_pow,
    torusL2Norm_sq_eq_ofReal (continuous_gradient hsq),
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  gcongr
  have h := hu.integral_norm_gradient_sqrt_sq_le hb hb_per hb_div hε
  linarith

/-- **The `H¹` bound for `√u`** (graph node `thm:stationary-bounds#entropy-seed`, l.1770–1771):
there is a finite constant `C_b`, depending only on `b`, such that `‖√u‖_{H¹} ≤ C_b` for every
`ε > 0` and every normalized smooth solution `u` of `eq:stationary-approx`. -/
theorem exists_h1Norm_sqrt_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      h1Norm (fun x => Real.sqrt (u x)) (∇ fun x => Real.sqrt (u x)) ≤ C := by
  refine ⟨(1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4).toNNReal,
    fun ε hε u hu => ?_⟩
  have hK : 1 ≤ 1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4 :=
    le_add_of_nonneg_right (by positivity)
  change (torusL2Norm (fun x => Real.sqrt (u x)) ^ 2
      + torusL2Norm (∇ fun x => Real.sqrt (u x)) ^ 2) ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4)
  calc (torusL2Norm (fun x => Real.sqrt (u x)) ^ 2
        + torusL2Norm (∇ fun x => Real.sqrt (u x)) ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal
          (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (torusL2Norm_sqrt_sq_add_le hb hb_per hb_div hε hu) (by norm_num)
    _ ≤ ENNReal.ofReal
          (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hK) (by norm_num)
    _ = ENNReal.ofReal
          (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4) :=
        ENNReal.rpow_one _

/-- **The seed** `eq:u-seed` (graph node `thm:stationary-bounds#entropy-seed`, l.1772–1779): for
`n ≥ 2`, with `μ` the Sobolev exponent of `eq:mu-def`, there is a finite constant `C_b`,
depending only on `n` and `b`, such that `‖u‖_{L^μ} = ‖√u‖²_{L^{2μ}} ≤ C_b` for every `ε > 0` and
every normalized smooth solution `u` of `eq:stationary-approx`. -/
theorem exists_eLpNorm_sobolevExponent_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      eLpNorm u (ENNReal.ofReal (sobolevExponent n)) torusVolume =
          eLpNorm (fun x => Real.sqrt (u x)) (ENNReal.ofReal (2 * sobolevExponent n))
            torusVolume ^ 2 ∧
        eLpNorm u (ENNReal.ofReal (sobolevExponent n)) torusVolume ≤ C := by
  obtain ⟨Cn, hCn⟩ := exists_eLpNorm_sq_le_sobolev hn
  refine ⟨Cn * (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4).toNNReal,
    fun ε hε u hu => ?_⟩
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  obtain ⟨hsq, hsq_per⟩ := contDiff_sqrt_comp hb hb_per hε hu
  have hμ : 0 < sobolevExponent n := zero_lt_one.trans (one_lt_sobolevExponent hn)
  -- `‖u‖_{L^μ} = ‖(√u)²‖_{L^μ} = ‖√u‖²_{L^{2μ}}`
  have heq : eLpNorm u (ENNReal.ofReal (sobolevExponent n)) torusVolume =
      eLpNorm (fun x => Real.sqrt (u x)) (ENNReal.ofReal (2 * sobolevExponent n))
        torusVolume ^ 2 := by
    have h : eLpNorm (fun x => ‖Real.sqrt (u x)‖ ^ (2 : ℝ)) (ENNReal.ofReal (sobolevExponent n))
        torusVolume = eLpNorm (fun x => Real.sqrt (u x))
          (ENNReal.ofReal (sobolevExponent n) * ENNReal.ofReal 2) torusVolume ^ (2 : ℝ) :=
      eLpNorm_norm_rpow _ hsq.continuous.aestronglyMeasurable two_pos
    have hfun : (fun x => ‖Real.sqrt (u x)‖ ^ (2 : ℝ)) = u := funext fun x => by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hpos x).le]
    rwa [hfun, ← ENNReal.ofReal_mul hμ.le, mul_comm (sobolevExponent n), ENNReal.rpow_two] at h
  refine ⟨heq, ?_⟩
  -- the Sobolev embedding applied to `f = √u`
  calc eLpNorm u (ENNReal.ofReal (sobolevExponent n)) torusVolume
      = eLpNorm (fun x => Real.sqrt (u x)) (ENNReal.ofReal (2 * sobolevExponent n))
          torusVolume ^ 2 := heq
    _ ≤ Cn * (torusL2Norm (∇ fun x => Real.sqrt (u x)) ^ 2
          + torusL2Norm (fun x => Real.sqrt (u x)) ^ 2) := hCn _ hsq hsq_per
    _ ≤ Cn * ENNReal.ofReal
          (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal / 4) := by
        rw [add_comm]
        gcongr
        exact torusL2Norm_sqrt_sq_add_le hb hb_per hb_div hε hu
    _ = ↑(Cn * (1 + (eLpNorm (divergence (acceleration b)) ∞ torusVolume).toReal
          / 4).toNNReal) := by
        rw [ENNReal.coe_mul]
        rfl

end StationaryKFP
