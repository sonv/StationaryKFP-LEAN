/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.H1Operators
import StationaryKFP.Macroscopic.ResolventEstimateH1
import StationaryKFP.Torus.H1ProductRule
import StationaryKFP.Torus.WeakCompactness
import StationaryKFP.Macroscopic.WeakEquation
import StationaryKFP.Torus.OperatorBounds
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Transport correctors and the macroscopic rate

Source `main-ndim-projection.tex` at commit `1f1676f`. This module proves the
graph nodes `thm:limit-corrector-rate#error-equation` (Step 1, l.4718–4747),
`#approximate-corrector` (Step 2, l.4748–4781), `#difference-quotient` (Step 3, l.4784–4789),
`#exact-corrector-sufficiency` (Step 4, l.4809–4814) and `#corrector-necessity` (Step 5,
l.4816–4847) of Theorem `thm:limit-corrector-rate`, and `prop:macroscopic-rate#equivalence`
(l.4899–4911, proof l.4923) and `#exact-case` (l.4913, proof l.4925–4926) of Proposition
`prop:macroscopic-rate`. It also proves the competitor form of `#converse-bound` (l.4783–4804);
`𝔎_b(ε) → 0` (l.4805–4807) is proved in `Macroscopic/SelectedLimitRate`. The infimum `𝔎_b` of
`eq:rate-functional` is never defined: the upper bounds are stated for every competitor
`χ ∈ V`, and the converse bound for the one competitor `χ_ε = e_ε/ε`, which bounds `𝔎_b(ε)` from
above. The estimates hold for every `ε > 0` (conclusion (i) of `lem:resolvent`, in its Lean form
`exists_h1Norm_le_mul_hMinusOneNorm_h1`, is uniform in `ε > 0`; the source has `0 < ε ≤ 1`).

The route is ruling R6's "Theorem 1.4 without citing Theorem 1.3": each citation of Theorem
`thm:selected-stationary-limit` is discharged by the premises on `u₀` (`IsFirstIntegral b u₀ Du₀`
and `∫ u₀ = 1`) or by the rate hypothesis. Nothing assumes Theorem 1.3, the convergence
`u_ε → u₀`, `𝔎_b(ε) → 0`, or any frozen anchor. The solution `u_ε` enters only through
`IsCorrectedStationaryDensity b ε u`. Through conclusion (i) of `lem:resolvent`
(`exists_h1Norm_le_mul_hMinusOneNorm_h1`), the estimates also use, inside that lemma's proof, the
positive normalized solution at the same `ε` (`exists_isCorrectedStationaryDensity` and the
Kato–Hopf route) as the weight of `lem:resolvent`, as the source's proof of (i) does;
`#exact-case` uses (ii) (`ae_eq_of_weakTransport_eq_mul_weakDiffusion`), whose proof uses (i).
Nothing else uses the existence or uniqueness of `u_ε`, and nothing assumes the Krein–Rutman
theorem, a maximum principle beyond the lemmas of the Kato–Hopf route, or elliptic regularity.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Private helpers -/

/-- A smooth periodic flow is essentially bounded. -/
private theorem memLp_top_flow {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : MemLp b ⊤ torusVolume :=
  hb_per.memLp_top hb.continuous

/-- The acceleration of a smooth periodic flow is essentially bounded. -/
private theorem memLp_top_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : MemLp (acceleration b) ⊤ torusVolume :=
  hb_per.isPeriodic_acceleration.memLp_top (continuous_acceleration (hb.of_le (by simp)))

/-- A smooth periodic function is an `H¹` pair with its classical gradient. -/
private theorem isPeriodicH1With_of_contDiff {v : Vec n → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_per : IsPeriodic v) : IsPeriodicH1With v (∇ v) :=
  isPeriodicH1With_gradient (hv.of_le (by simp)) hv_per

/-- A constant is an `H¹` pair with gradient `0`. -/
private theorem isPeriodicH1With_const (c : ℝ) :
    IsPeriodicH1With (fun _ : Vec n => c) (fun _ => 0) := by
  have h := isPeriodicH1With_gradient (w := fun _ : Vec n => c) contDiff_const (fun _ _ => rfl)
  rwa [show (∇ fun _ : Vec n => c) = fun _ => 0 from funext fun x => gradient_fun_const x c] at h

/-- The constant `C_G = 1 + ‖c‖_{L^∞}` of `eq:rate-operator-bounds` is finite and at least `1`. -/
private theorem one_le_toReal_constG {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    1 + eLpNorm (acceleration b) ⊤ torusVolume ≠ ⊤ ∧
      1 ≤ (1 + eLpNorm (acceleration b) ⊤ torusVolume).toReal := by
  have hne : 1 + eLpNorm (acceleration b) ⊤ torusVolume ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (memLp_top_acceleration hb hb_per).eLpNorm_ne_top⟩
  refine ⟨hne, ?_⟩
  have h := ENNReal.toReal_mono hne (le_self_add : (1 : ℝ≥0∞) ≤ 1 + _)
  rwa [ENNReal.toReal_one] at h

/-- `x + y ≤ √2 (x² + y²)^{1/2}` in `ℝ≥0∞` (Cauchy–Schwarz in `ℝ²`). -/
private theorem add_le_sqrt_two_mul_rpow (x y : ℝ≥0∞) :
    x + y ≤ ENNReal.ofReal (Real.sqrt 2) * (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := by
  have h2 : ENNReal.ofReal (Real.sqrt 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp [ENNReal.top_rpow_of_pos, ENNReal.mul_top h2]
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [ENNReal.top_rpow_of_pos, ENNReal.mul_top h2]
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy]
  have ha : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow hb,
    ← ENNReal.ofReal_add (sq_nonneg x.toReal) (sq_nonneg y.toReal),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add ha hb]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
  refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
  nlinarith [sq_nonneg (x.toReal - y.toReal)]

/-- `(a² + h²)^{1/2} ≤ (c² + 1)^{1/2} h` in `ℝ≥0∞` when `a ≤ c h` and `0 ≤ c`. -/
private theorem rpow_sq_add_sq_le {a h : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (ha : a ≤ ENNReal.ofReal c * h) :
    (a ^ 2 + h ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (c ^ 2 + 1)) * h := by
  have hs : ENNReal.ofReal (Real.sqrt (c ^ 2 + 1)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rcases eq_or_ne h ⊤ with rfl | hh
  · rw [ENNReal.mul_top hs]
    exact le_top
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh) ha
  have hA : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hH : 0 ≤ h.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal ha', ← ENNReal.ofReal_toReal hh] at ha ⊢
  rw [← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at ha
  rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_pow hH,
    ← ENNReal.ofReal_add (sq_nonneg a.toReal) (sq_nonneg h.toReal),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow]
  calc Real.sqrt (a.toReal ^ 2 + h.toReal ^ 2)
      ≤ Real.sqrt ((c ^ 2 + 1) * h.toReal ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [mul_le_mul ha ha hA (by positivity)]
    _ = Real.sqrt (c ^ 2 + 1) * h.toReal := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hH]

/-! ### Step 1: the error equation -/

/-- **Step 1 of `thm:limit-corrector-rate`, the error `e_ε`** (graph node
`thm:limit-corrector-rate#error-equation`, l.4718–4733): for every real `ε`, every normalized
solution `u` of `eq:stationary-approx` at `ε` and every first integral `u₀ ∈ 𝓘_b` with mass one,
`e_ε = u − u₀ ∈ V` (l.4718–4719), and against every `H¹` test `𝓛_ε u = 0` and `b·∇ₓu₀ = 0`
(l.4727–4732), `𝓛_ε u₀ = −εGu₀` and `𝓛_ε e_ε = εGu₀` (l.4733), with `𝓛_ε = b·∇ₓ − εG`
(`eq:Leps-def`, l.686–692) and the weak pairings of `eq:weak-operators` (l.663–671). The citation
of Theorem `thm:selected-stationary-limit` at l.4727 is discharged by `hu₀` and `hu₀_mass` (R6,
"Theorem 1.4 without citing Theorem 1.3"). Route: `weakTransport_eq_mul_weakDiffusion` for `u`,
`IsFirstIntegral.weakTransport_left_eq_zero` for `u₀`, and the linearity lemmas
`weakTransport_sub_left`, `weakDiffusion_sub_left`. -/
theorem IsCorrectedStationaryDensity.weakTransport_sub_mul_weakDiffusion_sub_eq
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n}
    (hu₀ : IsFirstIntegral b u₀ Du₀) (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1) :
    (IsPeriodicH1With (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ∧
        ∫ x, (u x - u₀ x) ∂torusVolume = 0) ∧
      ∀ φ Dφ, IsPeriodicH1With φ Dφ →
        weakTransport b u φ Dφ - ε * weakDiffusion b u (∇ u) φ Dφ = 0 ∧
        weakTransport b u₀ φ Dφ = 0 ∧
        weakTransport b u₀ φ Dφ - ε * weakDiffusion b u₀ Du₀ φ Dφ =
          -(ε * weakDiffusion b u₀ Du₀ φ Dφ) ∧
        weakTransport b (fun x => u x - u₀ x) φ Dφ -
            ε * weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) φ Dφ =
          ε * weakDiffusion b u₀ Du₀ φ Dφ := by
  have hbtop := memLp_top_flow hb hb_per
  have hctop := memLp_top_acceleration hb hb_per
  have huH := isPeriodicH1With_of_contDiff hu.1 hu.2.1
  refine ⟨⟨huH.sub hu₀.1, ?_⟩, fun φ Dφ hφ => ?_⟩
  · rw [integral_sub (huH.2.2.1.integrable one_le_two) (hu₀.1.2.2.1.integrable one_le_two),
      hu.2.2.2, hu₀_mass, sub_self]
  · have h1 : weakTransport b u φ Dφ = ε * weakDiffusion b u (∇ u) φ Dφ :=
      weakTransport_eq_mul_weakDiffusion hb hb_per hb_div hu hφ
    have h2 : weakTransport b u₀ φ Dφ = 0 :=
      IsFirstIntegral.weakTransport_left_eq_zero hb hb_per hb_div hu₀ hφ
    refine ⟨by rw [h1, sub_self], h2, by rw [h2, zero_sub], ?_⟩
    rw [weakTransport_sub_left hbtop huH.2.2.1 hu₀.1.2.2.1 φ hφ.2.2.2.1,
      weakDiffusion_sub_left hctop huH.2.2.1 huH.2.2.2.1 hu₀.1.2.2.1 hu₀.1.2.2.2.1 φ
        hφ.2.2.2.1, h1, h2]
    ring

/-- **Step 1 of `thm:limit-corrector-rate`, the corrected error `w_{ε,χ}`** (graph node
`thm:limit-corrector-rate#error-equation`, `eq:rate-error-residual`, l.4734–4746): in the setting
of the previous target and for every `χ ∈ H¹` (the source takes `χ ∈ V`), the corrected error
`w_{ε,χ} = e_ε − εχ` is in `H¹`, with mean zero when `χ ∈ V` (l.4734), and against every `H¹`
test `𝓛_ε w_{ε,χ} = ε(Gu₀ − b·∇ₓχ) + ε²Gχ` (l.4736–4744). The identity uses no second
derivatives of `u₀` or `χ` (l.4745–4746). Route: the previous target and the linearity of the weak
pairings in the density (`Torus/H1Operators`). -/
theorem IsCorrectedStationaryDensity.weakTransport_sub_mul_weakDiffusion_sub_sub_eq
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n}
    (hu₀ : IsFirstIntegral b u₀ Du₀) (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1)
    {χ : Vec n → ℝ} {Dχ : Vec n → Vec n} (hχ : IsPeriodicH1With χ Dχ) :
    IsPeriodicH1With (fun x => u x - u₀ x - ε * χ x) (fun x => ∇ u x - Du₀ x - ε • Dχ x) ∧
      (∫ x, χ x ∂torusVolume = 0 → ∫ x, (u x - u₀ x - ε * χ x) ∂torusVolume = 0) ∧
      ∀ φ Dφ, IsPeriodicH1With φ Dφ →
        weakTransport b (fun x => u x - u₀ x - ε * χ x) φ Dφ -
            ε * weakDiffusion b (fun x => u x - u₀ x - ε * χ x)
              (fun x => ∇ u x - Du₀ x - ε • Dχ x) φ Dφ =
          ε * (weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) +
            ε ^ 2 * weakDiffusion b χ Dχ φ Dφ := by
  have hbtop := memLp_top_flow hb hb_per
  have hctop := memLp_top_acceleration hb hb_per
  obtain ⟨⟨he, he0⟩, hid⟩ :=
    IsCorrectedStationaryDensity.weakTransport_sub_mul_weakDiffusion_sub_eq hb hb_per
      hb_div hu hu₀ hu₀_mass
  have hεχ := hχ.const_mul ε
  refine ⟨he.sub hεχ, fun hχ0 => ?_, fun φ Dφ hφ => ?_⟩
  · rw [integral_sub (he.2.2.1.integrable one_le_two) (hεχ.2.2.1.integrable one_le_two), he0,
      integral_const_mul, hχ0, mul_zero, sub_zero]
  · obtain ⟨-, -, -, h4⟩ := hid φ Dφ hφ
    rw [weakTransport_sub_left hbtop he.2.2.1 hεχ.2.2.1 φ hφ.2.2.2.1,
      weakDiffusion_sub_left hctop he.2.2.1 he.2.2.2.1 hεχ.2.2.1 hεχ.2.2.2.1 φ hφ.2.2.2.1,
      weakTransport_const_mul_left, weakDiffusion_const_mul_left]
    linear_combination h4

/-! ### Step 2: the approximate-corrector estimates -/

/-- **Step 2 of `thm:limit-corrector-rate`, the approximate-corrector estimates** (graph node
`thm:limit-corrector-rate#approximate-corrector`, l.4748–4781): for `n ≥ 2` there are constants
`C_R, C_G > 0`, depending only on `n` and `b` and chosen before `ε`, `u`, `u₀` and the corrector
(l.4720–4723), such that for every `ε > 0` (the source: `0 < ε ≤ 1`), every normalized solution
`u` of `eq:stationary-approx` at `ε`, every first integral `u₀ ∈ 𝓘_b` with mass one and every
`χ ∈ H¹`, with `R = ‖Gu₀ − b·∇ₓχ‖_{H⁻¹}`:
* for `χ ∈ V`, `‖w_{ε,χ}‖_{H¹} ≤ C_R R + C_R C_G ε ‖χ‖_{H¹}` (l.4753–4759) and
  `‖e_ε‖_{H¹} ≤ C_R R + (1 + C_R C_G) ε ‖χ‖_{H¹}` (`eq:rate-explicit-upper`, l.4760–4766), and the
  competitor form of the upper half of `eq:rate-functional-equivalence`,
  `‖e_ε‖_{H¹} ≤ √2 max{C_R, 1 + C_R C_G} (R² + ε² ‖χ‖²_{H¹})^{1/2}` (l.4772–4778), which for
  every `χ ∈ V` is the bound by the infimum `𝔎_b(ε)` (l.4779–4781; no definition of `𝔎_b` is
  introduced);
* for every `χ ∈ H¹`, `eq:approximate-transport-rate` with `C_b = max{C_R, 1 + C_R C_G}`:
  `‖e_ε‖_{H¹} ≤ C_b (R + ε ‖χ − ∫ χ‖_{H¹})` (l.4767–4771).
Route: Step 1 at `χ ∈ V`, (i) on `H¹` (`exists_h1Norm_le_mul_hMinusOneNorm_h1`) for
`w_{ε,χ} ∈ V`, `hMinusOneNorm_weakDiffusion_le` (`eq:rate-operator-bounds`, `C_G = 1 + ‖c‖_{L^∞}`),
the dual-norm algebra and `h1Norm_add_le`; then `χ − ∫ χ ∈ V` with the same transport term
(`b·∇ₓ1 = 0`, l.4768–4769), and `x + y ≤ √2 (x² + y²)^{1/2}`. -/
theorem exists_h1Norm_sub_le_of_approximate_corrector (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ CR CG : ℝ, 0 < CR ∧ 0 < CG ∧
      ∀ ε, 0 < ε → ∀ u, IsCorrectedStationaryDensity b ε u →
      ∀ u₀ Du₀, IsFirstIntegral b u₀ Du₀ → ∫ x, u₀ x ∂torusVolume = 1 →
      ∀ χ Dχ, IsPeriodicH1With χ Dχ →
        (∫ x, χ x ∂torusVolume = 0 →
          h1Norm (fun x => u x - u₀ x - ε * χ x) (fun x => ∇ u x - Du₀ x - ε • Dχ x) ≤
              ENNReal.ofReal CR * hMinusOneNorm (fun φ Dφ =>
                  weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) +
                ENNReal.ofReal (CR * CG * ε) * h1Norm χ Dχ ∧
          h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ≤
              ENNReal.ofReal CR * hMinusOneNorm (fun φ Dφ =>
                  weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) +
                ENNReal.ofReal ((1 + CR * CG) * ε) * h1Norm χ Dχ ∧
          h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ≤
            ENNReal.ofReal (Real.sqrt 2 * max CR (1 + CR * CG)) *
              (hMinusOneNorm (fun φ Dφ =>
                    weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) ^ 2 +
                  ENNReal.ofReal (ε ^ 2) * h1Norm χ Dχ ^ 2) ^ (1 / 2 : ℝ)) ∧
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ≤
          ENNReal.ofReal (max CR (1 + CR * CG)) *
            (hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) +
              ENNReal.ofReal ε * h1Norm (fun x => χ x - ∫ y, χ y ∂torusVolume) Dχ) := by
  obtain ⟨CR, hCR, hres⟩ := exists_h1Norm_le_mul_hMinusOneNorm_h1 hn hb hb_per hb_div
  obtain ⟨hCGtop, hCG1⟩ := one_le_toReal_constG hb hb_per
  set CG' := 1 + eLpNorm (acceleration b) ⊤ torusVolume
  have hCGpos : 0 < CG'.toReal := lt_of_lt_of_le one_pos hCG1
  have hbtop := memLp_top_flow hb hb_per
  -- the `V`-form: `eq:rate-explicit-upper` with the bound on `w_{ε,χ}`
  have key : ∀ ε, 0 < ε → ∀ u, IsCorrectedStationaryDensity b ε u →
      ∀ u₀ Du₀, IsFirstIntegral b u₀ Du₀ → ∫ x, u₀ x ∂torusVolume = 1 →
      ∀ χ Dχ, IsPeriodicH1With χ Dχ → ∫ x, χ x ∂torusVolume = 0 →
        h1Norm (fun x => u x - u₀ x - ε * χ x) (fun x => ∇ u x - Du₀ x - ε • Dχ x) ≤
            ENNReal.ofReal CR * hMinusOneNorm (fun φ Dφ =>
                weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) +
              ENNReal.ofReal (CR * CG'.toReal * ε) * h1Norm χ Dχ ∧
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ≤
            ENNReal.ofReal CR * hMinusOneNorm (fun φ Dφ =>
                weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) +
              ENNReal.ofReal ((1 + CR * CG'.toReal) * ε) * h1Norm χ Dχ := by
    intro ε hε u hu u₀ Du₀ hu₀ hu₀_mass χ Dχ hχ hχ0
    obtain ⟨hw, hw0, hid⟩ :=
      IsCorrectedStationaryDensity.weakTransport_sub_mul_weakDiffusion_sub_sub_eq hb
        hb_per hb_div hu hu₀ hu₀_mass hχ
    set R := hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ)
    -- the dual norm of the residual `ε (Gu₀ − b·∇ₓχ) + ε² Gχ`
    have hL : hMinusOneNorm (fun φ Dφ =>
        weakTransport b (fun x => u x - u₀ x - ε * χ x) φ Dφ -
          ε * weakDiffusion b (fun x => u x - u₀ x - ε * χ x)
            (fun x => ∇ u x - Du₀ x - ε • Dχ x) φ Dφ) ≤
        ENNReal.ofReal ε * R + ENNReal.ofReal (ε ^ 2) * (CG' * h1Norm χ Dχ) := by
      rw [hMinusOneNorm_congr hid]
      refine (hMinusOneNorm_add_le _ _).trans ?_
      rw [hMinusOneNorm_const_mul, hMinusOneNorm_const_mul, Real.enorm_of_nonneg hε.le,
        Real.enorm_of_nonneg (sq_nonneg ε)]
      gcongr
      exact hMinusOneNorm_weakDiffusion_le hb hb_per hχ
    have hwle : h1Norm (fun x => u x - u₀ x - ε * χ x) (fun x => ∇ u x - Du₀ x - ε • Dχ x) ≤
        ENNReal.ofReal (CR / ε) *
          (ENNReal.ofReal ε * R + ENNReal.ofReal (ε ^ 2) * (CG' * h1Norm χ Dχ)) := by
      refine (hres ε hε _ _ hw (hw0 hχ0)).trans ?_
      gcongr
    have hε2 : ENNReal.ofReal (CR / ε) * ENNReal.ofReal ε = ENNReal.ofReal CR := by
      rw [← ENNReal.ofReal_mul (div_nonneg hCR.le hε.le), div_mul_cancel₀ _ hε.ne']
    have hε3 : ENNReal.ofReal (CR / ε) * (ENNReal.ofReal (ε ^ 2) * CG') =
        ENNReal.ofReal (CR * CG'.toReal * ε) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hCGtop]
      rw [← ENNReal.ofReal_mul (sq_nonneg ε), ← ENNReal.ofReal_mul (div_nonneg hCR.le hε.le)]
      congr 1
      field_simp
    have hw' : h1Norm (fun x => u x - u₀ x - ε * χ x) (fun x => ∇ u x - Du₀ x - ε • Dχ x) ≤
        ENNReal.ofReal CR * R + ENNReal.ofReal (CR * CG'.toReal * ε) * h1Norm χ Dχ := by
      calc _ ≤ ENNReal.ofReal (CR / ε) *
            (ENNReal.ofReal ε * R + ENNReal.ofReal (ε ^ 2) * (CG' * h1Norm χ Dχ)) := hwle
        _ = ENNReal.ofReal (CR / ε) * ENNReal.ofReal ε * R +
            ENNReal.ofReal (CR / ε) * (ENNReal.ofReal (ε ^ 2) * CG') * h1Norm χ Dχ := by ring
        _ = _ := by rw [hε2, hε3]
    refine ⟨hw', ?_⟩
    -- `e_ε = w_{ε,χ} + ε χ`
    have htri := h1Norm_add_le (fun x => u x - u₀ x - ε * χ x) (fun x => ε * χ x)
      (fun x => ∇ u x - Du₀ x - ε • Dχ x) (fun x => ε • Dχ x)
    simp only [sub_add_cancel] at htri
    rw [h1Norm_const_mul, Real.enorm_of_nonneg hε.le] at htri
    refine htri.trans ((add_le_add_left hw' _).trans (le_of_eq ?_))
    rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) hε.le]
    congr 3
    ring
  refine ⟨CR, CG'.toReal, hCR, hCGpos,
    fun ε hε u hu u₀ Du₀ hu₀ hu₀_mass χ Dχ hχ => ⟨fun hχ0 => ?_, ?_⟩⟩
  · obtain ⟨hw, he⟩ := key ε hε u hu u₀ Du₀ hu₀ hu₀_mass χ Dχ hχ hχ0
    refine ⟨hw, he, he.trans ?_⟩
    set R := hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ)
    have hA : ENNReal.ofReal CR ≤ ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hB : ENNReal.ofReal ((1 + CR * CG'.toReal) * ε) ≤
        ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (le_max_of_le_left hCR.le)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
    calc ENNReal.ofReal CR * R + ENNReal.ofReal ((1 + CR * CG'.toReal) * ε) * h1Norm χ Dχ
        ≤ ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * R +
            ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * ENNReal.ofReal ε * h1Norm χ Dχ := by
          gcongr
      _ = ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * (R + ENNReal.ofReal ε * h1Norm χ Dχ) := by
          ring
      _ ≤ ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) *
            (ENNReal.ofReal (Real.sqrt 2) *
              (R ^ 2 + (ENNReal.ofReal ε * h1Norm χ Dχ) ^ 2) ^ (1 / 2 : ℝ)) := by
          gcongr
          exact add_le_sqrt_two_mul_rpow _ _
      _ = ENNReal.ofReal (Real.sqrt 2 * max CR (1 + CR * CG'.toReal)) *
            (R ^ 2 + ENNReal.ofReal (ε ^ 2) * h1Norm χ Dχ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← ENNReal.ofReal_pow hε.le,
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          ring
  · -- `χ ∈ H¹`: subtract the mean
    set c := ∫ y, χ y ∂torusVolume
    have hχ' : IsPeriodicH1With (fun x => χ x - c) (fun x => Dχ x - 0) :=
      hχ.sub (isPeriodicH1With_const c)
    simp only [sub_zero] at hχ'
    have hc0 : ∫ x, (χ x - c) ∂torusVolume = 0 := by
      have hvol : (torusVolume : Measure (Vec n)).real univ = 1 := by
        rw [measureReal_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one]
      rw [integral_sub (hχ.2.2.1.integrable one_le_two) (integrable_const c), integral_const,
        hvol, one_smul, sub_self]
    -- the same transport term (`b·∇ₓ1 = 0`)
    have hR : hMinusOneNorm (fun φ Dφ =>
          weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b (fun x => χ x - c) φ Dφ) =
        hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) := by
      refine hMinusOneNorm_congr fun φ Dφ hφ => ?_
      rw [weakTransport_sub_left hbtop hχ.2.2.1 (isPeriodicH1With_const c).2.2.1 φ hφ.2.2.2.1,
        weakTransport_eq_integral_mul_inner hb hb_per hb_div (isPeriodicH1With_const c) hφ]
      simp only [inner_zero_right, mul_zero, integral_zero, sub_zero]
    have he := (key ε hε u hu u₀ Du₀ hu₀ hu₀_mass _ _ hχ' hc0).2
    rw [hR] at he
    refine he.trans ?_
    set R := hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ)
    have hB : ENNReal.ofReal ((1 + CR * CG'.toReal) * ε) ≤
        ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (le_max_of_le_left hCR.le)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
    calc ENNReal.ofReal CR * R + ENNReal.ofReal ((1 + CR * CG'.toReal) * ε) *
          h1Norm (fun x => χ x - c) Dχ
        ≤ ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * R +
            ENNReal.ofReal (max CR (1 + CR * CG'.toReal)) * ENNReal.ofReal ε *
              h1Norm (fun x => χ x - c) Dχ := by
          gcongr
          exact le_max_left _ _
      _ = _ := by ring

/-! ### Step 4: an exact corrector gives the rate -/

/-- **Step 4 of `thm:limit-corrector-rate`, an exact corrector gives the first-order rate** (graph
node `thm:limit-corrector-rate#exact-corrector-sufficiency`, l.4809–4814,
`eq:exact-corrector-rate`, l.4705–4711): for `n ≥ 2` there is `C_b > 0`, depending only on `n` and
`b` and chosen before `ε` and `χ`, such that for every `ε > 0` (the source: `0 < ε ≤ 1`), every
normalized solution `u` at `ε`, every first integral `u₀ ∈ 𝓘_b` with mass one and every `χ ∈ H¹`
solving `b·∇ₓχ = Gu₀` in `H⁻¹`, `‖u − u₀‖_{H¹} ≤ C_b ε ‖χ − ∫ χ‖_{H¹}`. In particular
`‖u_ε − u₀‖_{H¹} = O(ε)`, with the `O`-constant `C_b ‖χ − ∫ χ‖_{H¹}` (finite, `h1Norm_ne_top`):
the sufficiency in `eq:first-order-rate-criterion`. Route: the last conclusion of the previous
target, whose residual `R` vanishes for an exact corrector (l.4811–4812). -/
theorem exists_h1Norm_sub_le_of_isTransportCorrector (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε → ∀ u, IsCorrectedStationaryDensity b ε u →
      ∀ u₀ Du₀, IsFirstIntegral b u₀ Du₀ → ∫ x, u₀ x ∂torusVolume = 1 →
      ∀ χ Dχ, IsPeriodicH1With χ Dχ → IsTransportCorrector b u₀ Du₀ χ →
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ≤
          ENNReal.ofReal (C * ε) * h1Norm (fun x => χ x - ∫ y, χ y ∂torusVolume) Dχ := by
  obtain ⟨CR, CG, hCR, -, h⟩ :=
    exists_h1Norm_sub_le_of_approximate_corrector hn hb hb_per hb_div
  refine ⟨max CR (1 + CR * CG), lt_max_of_lt_left hCR,
    fun ε hε u hu u₀ Du₀ hu₀ hu₀_mass χ Dχ hχ hχT => ?_⟩
  have hR : hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b χ φ Dφ) =
      0 := by
    rw [hMinusOneNorm_congr (ℓ' := fun φ Dφ => (0 : ℝ) * weakDiffusion b u₀ Du₀ φ Dφ)
      fun φ Dφ hφ => by
        rw [show weakTransport b χ φ Dφ = weakDiffusion b u₀ Du₀ φ Dφ from hχT φ Dφ hφ]
        ring,
      hMinusOneNorm_const_mul, enorm_zero, zero_mul]
  have h' := (h ε hε u hu u₀ Du₀ hu₀ hu₀_mass χ Dχ hχ).2
  rw [hR, zero_add, ← mul_assoc, ← ENNReal.ofReal_mul (le_max_of_le_left hCR.le)] at h'
  exact h'

/-! ### Step 3: the difference quotient and the converse bound -/

/-- **Step 3 of `thm:limit-corrector-rate`, the difference quotient** (graph node
`thm:limit-corrector-rate#difference-quotient`, l.4784–4789): for every `ε > 0`, every normalized
solution `u` at `ε` and every first integral `u₀ ∈ 𝓘_b` with mass one, `χ_ε = e_ε/ε` (written
`ε⁻¹ * (u − u₀)`) is in `V`, and against every `H¹` test
`b·∇ₓχ_ε = (b·∇ₓu − b·∇ₓu₀)/ε = Gu` (l.4786–4788). Route: Step 1 (`e_ε ∈ V`, `𝓛_ε u = 0`,
`b·∇ₓu₀ = 0`) and `weakTransport_const_mul_left`. -/
theorem IsCorrectedStationaryDensity.weakTransport_inv_mul_sub_eq {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (hu₀ : IsFirstIntegral b u₀ Du₀)
    (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1) :
    (IsPeriodicH1With (fun x => ε⁻¹ * (u x - u₀ x)) (fun x => ε⁻¹ • (∇ u x - Du₀ x)) ∧
        ∫ x, ε⁻¹ * (u x - u₀ x) ∂torusVolume = 0) ∧
      ∀ φ Dφ, IsPeriodicH1With φ Dφ →
        weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ =
            (weakTransport b u φ Dφ - weakTransport b u₀ φ Dφ) / ε ∧
          weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ = weakDiffusion b u (∇ u) φ Dφ := by
  obtain ⟨⟨he, he0⟩, hid⟩ :=
    IsCorrectedStationaryDensity.weakTransport_sub_mul_weakDiffusion_sub_eq hb hb_per
      hb_div hu hu₀ hu₀_mass
  have hbtop := memLp_top_flow hb hb_per
  have huH := isPeriodicH1With_of_contDiff hu.1 hu.2.1
  refine ⟨⟨he.const_mul ε⁻¹, by rw [integral_const_mul, he0, mul_zero]⟩, fun φ Dφ hφ => ?_⟩
  have hsplit : weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ =
      (weakTransport b u φ Dφ - weakTransport b u₀ φ Dφ) / ε := by
    rw [weakTransport_const_mul_left,
      weakTransport_sub_left hbtop huH.2.2.1 hu₀.1.2.2.1 φ hφ.2.2.2.1, div_eq_inv_mul]
  refine ⟨hsplit, ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hid φ Dφ hφ
  rw [hsplit, h2, sub_zero, div_eq_iff hε.ne']
  linarith

/-- **Step 3 of `thm:limit-corrector-rate`, the converse bound in competitor form** (graph node
`thm:limit-corrector-rate#converse-bound`, l.4783–4804; `𝔎_b(ε) → 0`, l.4805–4807, is not stated
here, since the source's argument for it uses the unconditional convergence of Theorem
`thm:selected-stationary-limit` and R6 approves no other argument): there is `C_G > 0`, depending
only on `n` and `b`, such that for every `ε > 0`, every normalized solution `u` at `ε` and every
first integral `u₀ ∈ 𝓘_b` with mass one, the competitor `χ_ε = e_ε/ε` is in `V` (l.4784–4785),
`Gu₀ − b·∇ₓχ_ε = −Ge_ε` against every `H¹` test and `εχ_ε = e_ε` (l.4790–4794), and
`(‖Gu₀ − b·∇ₓχ_ε‖²_{H⁻¹} + ε² ‖χ_ε‖²_{H¹})^{1/2} ≤ (C_G² + 1)^{1/2} ‖e_ε‖_{H¹}`
(`eq:rate-explicit-lower`, l.4795–4802), which bounds `𝔎_b(ε)` from above and gives
`k_b = (C_G² + 1)^{−1/2}` (l.4803–4804). Route: the previous target, `weakDiffusion_sub_left`,
`hMinusOneNorm_weakDiffusion_le` and `h1Norm_const_mul`. -/
theorem exists_competitor_le_mul_h1Norm_sub {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ CG : ℝ, 0 < CG ∧ ∀ ε, 0 < ε → ∀ u, IsCorrectedStationaryDensity b ε u →
      ∀ u₀ Du₀, IsFirstIntegral b u₀ Du₀ → ∫ x, u₀ x ∂torusVolume = 1 →
        (IsPeriodicH1With (fun x => ε⁻¹ * (u x - u₀ x)) (fun x => ε⁻¹ • (∇ u x - Du₀ x)) ∧
          ∫ x, ε⁻¹ * (u x - u₀ x) ∂torusVolume = 0) ∧
        (∀ φ Dφ, IsPeriodicH1With φ Dφ →
          weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ =
            -weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) φ Dφ) ∧
        (∀ x, ε * (ε⁻¹ * (u x - u₀ x)) = u x - u₀ x) ∧
        (hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ -
                weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ) ^ 2 +
              ENNReal.ofReal (ε ^ 2) *
                h1Norm (fun x => ε⁻¹ * (u x - u₀ x)) (fun x => ε⁻¹ • (∇ u x - Du₀ x)) ^ 2) ^
            (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.sqrt (CG ^ 2 + 1)) *
            h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) := by
  obtain ⟨hCGtop, hCG1⟩ := one_le_toReal_constG hb hb_per
  set CG' := 1 + eLpNorm (acceleration b) ⊤ torusVolume
  have hctop := memLp_top_acceleration hb hb_per
  refine ⟨CG'.toReal, lt_of_lt_of_le one_pos hCG1, fun ε hε u hu u₀ Du₀ hu₀ hu₀_mass => ?_⟩
  obtain ⟨hV, hid⟩ :=
    IsCorrectedStationaryDensity.weakTransport_inv_mul_sub_eq hb hb_per hb_div hε hu
      hu₀ hu₀_mass
  have huH := isPeriodicH1With_of_contDiff hu.1 hu.2.1
  have he := huH.sub hu₀.1
  have hG : ∀ φ Dφ, IsPeriodicH1With φ Dφ →
      weakDiffusion b u₀ Du₀ φ Dφ - weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ =
        -weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) φ Dφ := by
    intro φ Dφ hφ
    rw [(hid φ Dφ hφ).2, weakDiffusion_sub_left hctop huH.2.2.1 huH.2.2.2.1 hu₀.1.2.2.1
      hu₀.1.2.2.2.1 φ hφ.2.2.2.1]
    ring
  refine ⟨hV, hG, fun x => by field_simp, ?_⟩
  -- `‖Gu₀ − b·∇ₓχ_ε‖ = ‖Ge_ε‖ ≤ C_G ‖e_ε‖` and `ε ‖χ_ε‖ = ‖e_ε‖`
  have hA : hMinusOneNorm (fun φ Dφ => weakDiffusion b u₀ Du₀ φ Dφ -
        weakTransport b (fun x => ε⁻¹ * (u x - u₀ x)) φ Dφ) ≤
      ENNReal.ofReal CG'.toReal * h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) := by
    rw [hMinusOneNorm_congr (ℓ' := fun φ Dφ => (-1 : ℝ) *
        weakDiffusion b (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) φ Dφ)
      fun φ Dφ hφ => by rw [hG φ Dφ hφ]; ring,
      hMinusOneNorm_const_mul, enorm_neg, enorm_one, one_mul, ENNReal.ofReal_toReal hCGtop]
    exact hMinusOneNorm_weakDiffusion_le hb hb_per he
  have hN : ENNReal.ofReal (ε ^ 2) *
      h1Norm (fun x => ε⁻¹ * (u x - u₀ x)) (fun x => ε⁻¹ • (∇ u x - Du₀ x)) ^ 2 =
        h1Norm (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x) ^ 2 := by
    rw [h1Norm_const_mul (ε⁻¹) (fun x => u x - u₀ x) (fun x => ∇ u x - Du₀ x),
      Real.enorm_of_nonneg (inv_nonneg.2 hε.le), mul_pow, ← mul_assoc,
      ← ENNReal.ofReal_pow (inv_nonneg.2 hε.le), ← ENNReal.ofReal_mul (sq_nonneg ε),
      ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, ENNReal.ofReal_one, one_mul]
  rw [hN]
  exact rpow_sq_add_sq_le ENNReal.toReal_nonneg hA

/-! ### Step 5: a first-order rate gives an exact corrector -/

/-- **Step 5 of `thm:limit-corrector-rate`, a first-order rate produces an exact corrector**
(graph node `thm:limit-corrector-rate#corrector-necessity`, l.4816–4847), with the step's
intermediate claims: for a first integral `u₀ ∈ 𝓘_b` with mass one and a family `u` of normalized
solutions, if `‖u_ε − u₀‖_{H¹} ≤ C ε` for all small `ε > 0` (the source: `≤ C₀ ε` for
`0 < ε ≤ ε₀`, l.4817–4818), then there is a sequence `ε_j ↓ 0` (l.4819, after the passage to a
subsequence of l.4825–4826) along which `χ_j = e_{ε_j}/ε_j ∈ V` with `‖χ_j‖_{H¹} ≤ C`
(l.4820–4824), and `χ_j ⇀ χ` weakly in `H¹` (both components weakly in `L²`, as in
`exists_strictMono_isPeriodicH1With_weakLimit`) for some `χ ∈ V` (l.4825–4827) that solves
`b·∇ₓχ = Gu₀` in `H⁻¹` (l.4829–4846). The strong `H¹` convergence `u_{ε_j} → u₀` that the source
takes from Theorem `thm:selected-stationary-limit` (l.4838–4839) is the rate hypothesis itself
(R6). Route: `ε_j = ε₀/(j + 2)` with `(0, ε₀)` inside the rate's neighbourhood; Step 3 and
`h1Norm_const_mul` for `χ_j`; `exists_strictMono_isPeriodicH1With_weakLimit` for the
subsequence and the weak limit; the mean passes to the limit (test `g = 1`), the left side of
Step 3's identity by the weak `L²` limit (`g = ⟪b, Dφ⟫ ∈ L²`), the right side by
`tendsto_weakDiffusion_of_tendsto_torusL2Norm` and
`tendsto_torusL2Norm_of_tendsto_h1Norm`, and limits are unique. -/
theorem exists_isTransportCorrector_of_h1Norm_sub_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (hu₀ : IsFirstIntegral b u₀ Du₀)
    (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1) {u : ℝ → Vec n → ℝ}
    (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) {C : ℝ}
    (hrate : ∀ᶠ ε in 𝓝[>] 0,
      h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ≤ ENNReal.ofReal (C * ε)) :
    ∃ εs : ℕ → ℝ, StrictAnti εs ∧ (∀ j, 0 < εs j) ∧ Tendsto εs atTop (𝓝 0) ∧
      (∀ j, (IsPeriodicH1With (fun x => (εs j)⁻¹ * (u (εs j) x - u₀ x))
            (fun x => (εs j)⁻¹ • (∇ (u (εs j)) x - Du₀ x)) ∧
          ∫ x, (εs j)⁻¹ * (u (εs j) x - u₀ x) ∂torusVolume = 0) ∧
        h1Norm (fun x => (εs j)⁻¹ * (u (εs j) x - u₀ x))
          (fun x => (εs j)⁻¹ • (∇ (u (εs j)) x - Du₀ x)) ≤ ENNReal.ofReal C) ∧
      ∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ ∫ x, χ x ∂torusVolume = 0 ∧
        (∀ g, MemLp g 2 torusVolume → Tendsto (fun j =>
          ∫ x, (εs j)⁻¹ * (u (εs j) x - u₀ x) * g x ∂torusVolume) atTop
            (𝓝 (∫ x, χ x * g x ∂torusVolume))) ∧
        (∀ G, MemLp G 2 torusVolume → Tendsto (fun j =>
          ∫ x, ⟪(εs j)⁻¹ • (∇ (u (εs j)) x - Du₀ x), G x⟫ ∂torusVolume) atTop
            (𝓝 (∫ x, ⟪Dχ x, G x⟫ ∂torusVolume))) ∧
        IsTransportCorrector b u₀ Du₀ χ := by
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hrate
  have hε₀' : 0 < ε₀ := hε₀
  have hctop := memLp_top_acceleration hb hb_per
  -- the sequence `ε₀/(j + 2) ↓ 0` in `(0, ε₀)`
  set ε' : ℕ → ℝ := fun j => ε₀ / (j + 2) with hε'
  have hε'_pos : ∀ j, 0 < ε' j := fun j => div_pos hε₀' (by positivity)
  have hε'_lt : ∀ j, ε' j < ε₀ := fun j => by
    rw [hε', div_lt_iff₀ (by positivity)]
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hε'_anti : StrictAnti ε' := fun i j hij => by
    have hij' : (i : ℝ) < j := Nat.cast_lt.2 hij
    exact div_lt_div_of_pos_left hε₀' (by positivity) (by linarith)
  have hε'_lim : Tendsto ε' atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat ε₀).comp (tendsto_add_atTop_nat 2)
    refine h.congr fun j => ?_
    simp [hε', Function.comp_apply, Nat.cast_add]
  have hbound : ∀ j, h1Norm (fun x => u (ε' j) x - u₀ x) (fun x => ∇ (u (ε' j)) x - Du₀ x) ≤
      ENNReal.ofReal (C * ε' j) := fun j => hsub ⟨hε'_pos j, hε'_lt j⟩
  have hdq := fun j => IsCorrectedStationaryDensity.weakTransport_inv_mul_sub_eq hb
    hb_per hb_div (hε'_pos j) (hu _ (hε'_pos j)) hu₀ hu₀_mass
  -- `‖χ_j‖_{H¹} ≤ C`
  have hχbound : ∀ j, h1Norm (fun x => (ε' j)⁻¹ * (u (ε' j) x - u₀ x))
      (fun x => (ε' j)⁻¹ • (∇ (u (ε' j)) x - Du₀ x)) ≤ ENNReal.ofReal C := by
    intro j
    have hj := hε'_pos j
    rw [h1Norm_const_mul, Real.enorm_of_nonneg (inv_nonneg.2 hj.le)]
    calc ENNReal.ofReal (ε' j)⁻¹ *
          h1Norm (fun x => u (ε' j) x - u₀ x) (fun x => ∇ (u (ε' j)) x - Du₀ x)
        ≤ ENNReal.ofReal (ε' j)⁻¹ * ENNReal.ofReal (C * ε' j) := by
          gcongr
          exact hbound j
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hj.le)]
          congr 1
          field_simp
  obtain ⟨ψ, hψ, χ, Dχ, hχ, hlim, hDlim⟩ :=
    exists_strictMono_isPeriodicH1With_weakLimit
      (w := fun j x => (ε' j)⁻¹ * (u (ε' j) x - u₀ x))
      (Dw := fun j x => (ε' j)⁻¹ • (∇ (u (ε' j)) x - Du₀ x)) (fun j => (hdq j).1.1)
      ENNReal.ofReal_ne_top hχbound
  refine ⟨fun j => ε' (ψ j), hε'_anti.comp_strictMono hψ, fun j => hε'_pos (ψ j),
    hε'_lim.comp hψ.tendsto_atTop, fun j => ⟨(hdq (ψ j)).1, hχbound (ψ j)⟩, χ, Dχ, hχ, ?_,
    hlim, hDlim, ?_⟩
  · -- the mean passes to the weak limit (test `g = 1`)
    have h := hlim (fun _ => 1) (memLp_const 1)
    simp only [mul_one] at h
    have h0 : ∀ j, ∫ x, (ε' (ψ j))⁻¹ * (u (ε' (ψ j)) x - u₀ x) ∂torusVolume = 0 :=
      fun j => (hdq (ψ j)).1.2
    simp only [h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  · -- the identity `b·∇ₓχ_j = Gu_{ε_j}` passes to the limit
    intro φ Dφ hφ
    show weakTransport b χ φ Dφ = weakDiffusion b u₀ Du₀ φ Dφ
    -- `⟪b, Dφ⟫ ∈ L²`
    obtain ⟨M, hM⟩ := hb_per.exists_norm_le hb.continuous
    have hg : MemLp (fun x => ⟪b x, Dφ x⟫) 2 torusVolume := by
      refine MemLp.of_le (hφ.2.2.2.1.const_smul |M|)
        (hb.continuous.aestronglyMeasurable.inner hφ.2.2.2.1.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self M)) (norm_nonneg _))
    -- the left side converges weakly
    have hleft : Tendsto (fun j => weakTransport b
        (fun x => (ε' (ψ j))⁻¹ * (u (ε' (ψ j)) x - u₀ x)) φ Dφ) atTop
        (𝓝 (weakTransport b χ φ Dφ)) := (hlim _ hg).neg
    -- the right side converges strongly
    have hH : Tendsto (fun j => h1Norm (fun x => u (ε' (ψ j)) x - u₀ x)
        (fun x => ∇ (u (ε' (ψ j))) x - Du₀ x)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
        (fun j => hbound (ψ j))
      have h := ENNReal.tendsto_ofReal ((hε'_lim.comp hψ.tendsto_atTop).const_mul C)
      simpa [Function.comp_apply] using h
    obtain ⟨h1, h2⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hH
    have hz : (torusL2Norm fun x => Dφ x - Dφ x) = 0 := by
      simp only [sub_self]
      exact eLpNorm_fun_zero
    have hright := tendsto_weakDiffusion_of_tendsto_torusL2Norm hctop hu₀.1.2.2.1 hu₀.1.2.2.2.1
      hφ.2.2.2.1 h1 h2 (G := fun _ => Dφ) (by simp only [hz]; exact tendsto_const_nhds)
      (fun _ => φ) φ
    exact tendsto_nhds_unique (hleft.congr fun j => ((hdq (ψ j)).2 φ Dφ hφ).2) hright

/-! ### `prop:macroscopic-rate`: the criterion and the exact case -/

/-- **The macroscopic rate criterion** (graph node `prop:macroscopic-rate#equivalence`,
l.4899–4911, proof l.4923; `eq:first-order-rate-criterion` of `thm:limit-corrector-rate`,
l.4698–4704): for `n ≥ 2`, a first integral `u₀ ∈ 𝓘_b` with mass one and a family `u` of
normalized solutions, `‖u_ε − u₀‖_{H¹} = O(ε)` if and only if the transport corrector equation
`b·∇ₓχ = Gu₀` has a solution `χ ∈ H¹(𝕋ⁿ)` in `H⁻¹`. The statement is the first conjunct of the
frozen Theorem 1.4 (`StationaryKFP/Frozen/RateIffTransportCorrector.lean`), with
`IsSelectedLimit b u₀ Du₀` weakened to its first two conjuncts. Route: `→` is Step 5, `←` is
Step 4 with the constant `C_b ‖χ − ∫ χ‖_{H¹}` (finite by `h1Norm_ne_top`). -/
theorem exists_h1Norm_sub_le_iff_exists_isTransportCorrector (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (hu₀ : IsFirstIntegral b u₀ Du₀)
    (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1) {u : ℝ → Vec n → ℝ}
    (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    (∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
        h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x) ≤ ENNReal.ofReal (C * ε)) ↔
      ∃ χ Dχ, IsPeriodicH1With χ Dχ ∧ IsTransportCorrector b u₀ Du₀ χ := by
  constructor
  · rintro ⟨C, hrate⟩
    obtain ⟨-, -, -, -, -, χ, Dχ, hχ, -, -, -, hχT⟩ :=
      exists_isTransportCorrector_of_h1Norm_sub_le hb hb_per hb_div hu₀ hu₀_mass hu
        hrate
    exact ⟨χ, Dχ, hχ, hχT⟩
  · rintro ⟨χ, Dχ, hχ, hχT⟩
    obtain ⟨C, hC, hbound⟩ :=
      exists_h1Norm_sub_le_of_isTransportCorrector hn hb hb_per hb_div
    have hK : h1Norm (fun x => χ x - ∫ y, χ y ∂torusVolume) Dχ ≠ ⊤ :=
      h1Norm_ne_top (hχ.2.2.1.sub (memLp_const _)) hχ.2.2.2.1
    refine ⟨C * (h1Norm (fun x => χ x - ∫ y, χ y ∂torusVolume) Dχ).toReal, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine (hbound ε hε (u ε) (hu ε hε) u₀ Du₀ hu₀ hu₀_mass χ Dχ hχ hχT).trans (le_of_eq ?_)
    conv_lhs => rw [← ENNReal.ofReal_toReal hK]
    rw [← ENNReal.ofReal_mul (mul_nonneg hC.le hε.le), mul_right_comm]

/-- **The exact case `Gu₀ = 0`** (graph node `prop:macroscopic-rate#exact-case`, l.4913, proof
l.4925–4926): for `n ≥ 2`, every `ε > 0`, every normalized solution `u` at `ε` and every first
integral `u₀ ∈ 𝓘_b` with mass one and `Gu₀ = 0` in `H⁻¹` (`⟨Gu₀, φ⟩ = 0` for every `H¹` test),
`𝓛_ε u₀ = b·∇ₓu₀ − εGu₀ = 0` against every `H¹` test, and `u = u₀` almost everywhere on `ℝⁿ`,
with `∇ u = Du₀` almost everywhere. The citation of Theorem `thm:selected-stationary-limit` (`u₀ ∈
𝓘_b`, mass one) is discharged by `hu₀` and `hu₀_mass`. Route: conclusion (ii),
`ae_eq_of_weakTransport_eq_mul_weakDiffusion` (`lem:resolvent`, l.1998–1999), with `u` and `u₀` as
the two mass-one `H¹` solutions of `eq:stationary-u`. -/
theorem IsCorrectedStationaryDensity.ae_eq_of_weakDiffusion_eq_zero (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n}
    (hu₀ : IsFirstIntegral b u₀ Du₀) (hu₀_mass : ∫ x, u₀ x ∂torusVolume = 1)
    (hG : ∀ φ Dφ, IsPeriodicH1With φ Dφ → weakDiffusion b u₀ Du₀ φ Dφ = 0) :
    (∀ φ Dφ, IsPeriodicH1With φ Dφ →
        weakTransport b u₀ φ Dφ - ε * weakDiffusion b u₀ Du₀ φ Dφ = 0) ∧
      u =ᵐ[volume] u₀ ∧ ∇ u =ᵐ[volume] Du₀ := by
  have h1 :=
    IsCorrectedStationaryDensity.weakTransport_sub_mul_weakDiffusion_sub_eq hb hb_per
      hb_div hu hu₀ hu₀_mass
  have hL : ∀ φ Dφ, IsPeriodicH1With φ Dφ →
      weakTransport b u₀ φ Dφ - ε * weakDiffusion b u₀ Du₀ φ Dφ = 0 := by
    intro φ Dφ hφ
    rw [(h1.2 φ Dφ hφ).2.1, hG φ Dφ hφ]
    ring
  refine ⟨hL, ?_⟩
  exact ae_eq_of_weakTransport_eq_mul_weakDiffusion hn hb hb_per hb_div hε
    (isPeriodicH1With_of_contDiff hu.1 hu.2.1) hu₀.1 hu.2.2.2 hu₀_mass
    (fun φ Dφ hφ => by linarith [(h1.2 φ Dφ hφ).1])
    (fun φ Dφ hφ => by linarith [hL φ Dφ hφ])

end StationaryKFP
