/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Torus.Bounded

/-!
# The centered profile of a Gaussian-weighted density belongs to `𝒮_M`

The `𝒮_M` derivation of Appendix A (`main-ndim-projection.tex`, commit `1f1676f`, l.5452–5482;
graph nodes `app:weighted-smoothness#centered-derivatives`, `#weighted-integrability` and
`#phi-in-SM`), in the paper's variables: if `b` is smooth and `ℤⁿ`-periodic, `ρ` is smooth and
`ℤⁿ`-periodic in the position, and for some `ν > 1/2` every derivative, in `x` and `v` jointly, of
`g(x, v) = e^{ν|v|²/2} ρ(x, v)` is bounded on `ℝⁿ × ℝⁿ`, then the centered profile
`φ(x, y) = ρ(x, b(x) + y) / M(y)` of `eq:approx-1` belongs to `𝒮_M` (Definition `def:SM`,
l.1592–1597).

The proof follows l.5452–5481. With `y = v − b(x)`,
`φ = (2π)^{n/2} E G`, where `E(x, y) = exp(|y|²/2 − ν|b(x) + y|²/2)` and
`G(x, y) = g(x, b(x) + y)`.

- The centering map `(x, y) ↦ (x, b(x) + y)` has bounded derivatives of every order `≥ 1`, so by
  the Faà di Bruno bound `norm_iteratedFDeriv_comp_le` every derivative of `G` is bounded.
- The exponent of `E` has derivatives of order `≥ 1` bounded by `C (1 + |y|)²`, so the `k`-th
  derivative of `E` is bounded by `C_k (1 + |y|)^{2k} E` (again `norm_iteratedFDeriv_comp_le`,
  with `‖Dˡ exp‖ = exp`); these are the polynomial factors in `y` of l.5460–5462.
- `E(x, y) ≤ exp((1 − ν)|y|²/2 + ν‖b‖_∞|y|)`, whose square against `M` is
  `exp(−(ν − 1/2)|y|² + 2ν‖b‖_∞|y|)` up to a constant: integrable with every polynomial weight
  because `ν > 1/2` (l.5469–5473).
- By the Leibniz rule, `(1 + |y|)ᴺ ‖Dᵏ(E G)‖` is dominated by a finite sum of such weights, so it
  lies in `𝓗 = L²(M dx dy)`.

Only boundedness of the derivatives of `g` (not their decay) is used, and no upper bound on `ν`.
The weighted `L²` bounds (`memLp_weight_mul_norm_iteratedFDeriv_centeredProfile`) use only that
`b` is smooth with bounded derivatives of every order; neither `b` nor `ρ` needs to be periodic.
The periodicity of `b` and `ρ` enters `memSM_centeredProfile_of_exp_mul_bounded` through the
boundedness of the derivatives of `b` and through the `x`-periodicity clause of `𝒮_M`, which fails
for some smooth non-periodic `b` with bounded derivatives.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Nat RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Gaussian integrability with a linear correction -/

/-- `(1 + t)ʲ e^{−a t² + β t} ≤ j! e^{1 + (β + 1)² / (4a)}` for `t ≥ 0` and `a > 0`. -/
private theorem one_add_pow_mul_exp_neg_quadratic_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (β : ℝ) (j : ℕ) :
    (1 + t) ^ j * Real.exp (-a * t ^ 2 + β * t) ≤
      j ! * Real.exp (1 + (β + 1) ^ 2 / (4 * a)) := by
  have h1 : (1 + t) ^ j ≤ j ! * Real.exp (1 + t) := by
    have h := Real.pow_div_factorial_le_exp (1 + t) (by linarith) j
    rw [div_le_iff₀ (by positivity)] at h
    linarith [mul_comm (Real.exp (1 + t)) (j ! : ℝ)]
  have h2 : -a * t ^ 2 + β * t + (1 + t) ≤ 1 + (β + 1) ^ 2 / (4 * a) := by
    have hsq : 1 + (β + 1) ^ 2 / (4 * a) - (-a * t ^ 2 + β * t + (1 + t)) =
        (2 * a * t - (β + 1)) ^ 2 / (4 * a) := by
      field_simp
      ring
    have hnn : 0 ≤ (2 * a * t - (β + 1)) ^ 2 / (4 * a) := by positivity
    linarith
  calc (1 + t) ^ j * Real.exp (-a * t ^ 2 + β * t)
      ≤ j ! * Real.exp (1 + t) * Real.exp (-a * t ^ 2 + β * t) := by gcongr
    _ = j ! * Real.exp (-a * t ^ 2 + β * t + (1 + t)) := by
        rw [mul_assoc, ← Real.exp_add, add_comm (1 + t)]
    _ ≤ _ := by gcongr

/-- `(1 + |y|)ᵐ e^{−a|y|² + β|y|}` is integrable on `ℝⁿ` for `a > 0`. -/
private theorem integrable_one_add_norm_pow_mul_exp_neg_quadratic {a : ℝ} (ha : 0 < a) (β : ℝ)
    (m : ℕ) :
    Integrable fun y : Vec n => (1 + ‖y‖) ^ m * Real.exp (-a * ‖y‖ ^ 2 + β * ‖y‖) := by
  set C : ℝ := ((m + n + 1 : ℕ) ! : ℝ) * Real.exp (1 + (β + 1) ^ 2 / (4 * a))
  have hint : Integrable (fun y : Vec n => (1 + ‖y‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm (by simp)
  have hcont : Continuous fun y : Vec n =>
      (1 + ‖y‖) ^ m * Real.exp (-a * ‖y‖ ^ 2 + β * ‖y‖) := by
    fun_prop
  refine (hint.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hsplit : (1 + ‖y‖) ^ m =
      (1 + ‖y‖) ^ (m + n + 1) * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by
    rw [Real.rpow_neg hy.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← div_eq_mul_inv, ← Real.rpow_sub hy]
    congr 1
    push_cast
    ring
  rw [Real.norm_of_nonneg (by positivity), hsplit]
  have hb := one_add_pow_mul_exp_neg_quadratic_le ha (norm_nonneg y) β (m + n + 1)
  have hr : 0 ≤ (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by positivity
  calc (1 + ‖y‖) ^ (m + n + 1) * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) *
        Real.exp (-a * ‖y‖ ^ 2 + β * ‖y‖)
      = (1 + ‖y‖) ^ (m + n + 1) * Real.exp (-a * ‖y‖ ^ 2 + β * ‖y‖) *
          (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by ring
    _ ≤ C * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by gcongr

/-- The weight `(1 + |y|)ᴺ e^{(1 − ν)|y|²/2 + β|y|}` belongs to `𝓗 = L²(M dx dy)` when
`ν > 1/2` (l.5469–5473). -/
private theorem memLp_one_add_norm_pow_mul_exp {ν : ℝ} (hν : 1 / 2 < ν) (β : ℝ) (N : ℕ) :
    MemLp (fun p : Vec n × Vec n =>
      (1 + ‖p.2‖) ^ N * Real.exp ((1 - ν) / 2 * ‖p.2‖ ^ 2 + β * ‖p.2‖))
      2 gaussianPhaseMeasure := by
  have hM : Continuous (maxwellian : Vec n → ℝ) := contDiff_maxwellian.continuous
  have hmeas : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
    ENNReal.measurable_ofReal.comp (hM.measurable.comp measurable_snd)
  have hcont : Continuous fun p : Vec n × Vec n =>
      (1 + ‖p.2‖) ^ N * Real.exp ((1 - ν) / 2 * ‖p.2‖ ^ 2 + β * ‖p.2‖) := by fun_prop
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable,
    integrable_withDensity_iff hmeas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    phaseVolume_eq_torusVolume_prod]
  have hI := (integrable_one_add_norm_pow_mul_exp_neg_quadratic (n := n)
    (by linarith : 0 < ν - 1 / 2) (2 * β) (2 * N)).const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2))
  refine ((integrable_const (1 : ℝ)).mul_prod hI).congr (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (maxwellian_pos p.2).le]
  unfold maxwellian
  have hexp : Real.exp ((1 - ν) / 2 * ‖p.2‖ ^ 2 + β * ‖p.2‖) ^ 2 * Real.exp (-‖p.2‖ ^ 2 / 2) =
      Real.exp (-(ν - 1 / 2) * ‖p.2‖ ^ 2 + 2 * β * ‖p.2‖) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination (-(1 + ‖p.2‖) ^ (2 * N) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) * hexp

/-! ## Derivative bounds -/

/-- `‖Dˡ exp (t)‖ = eᵗ`. -/
private theorem norm_iteratedFDeriv_exp (l : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ l Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos t).le]

/-- The derivatives of order `≥ 1` of a continuous linear map are bounded by its norm. -/
private theorem norm_iteratedFDeriv_succ_continuousLinearMap_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (l : ℕ) (p : E) : ‖iteratedFDeriv ℝ (l + 1) L p‖ ≤ ‖L‖ := by
  rcases l with _ | l
  · rw [zero_add, norm_iteratedFDeriv_one, L.fderiv]
  · rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ ⇑L = fun _ => L from funext fun _ => L.fderiv, iteratedFDeriv_succ_const]
    simp

/-- The derivatives of a function of the position are dominated by those of the function. -/
private theorem norm_iteratedFDeriv_comp_fst_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : Vec n → F} (ha : ContDiff ℝ ∞ a) (i : ℕ) (p : Vec n × Vec n) :
    ‖iteratedFDeriv ℝ i (fun q : Vec n × Vec n => a q.1) p‖ ≤ ‖iteratedFDeriv ℝ i a p.1‖ := by
  set L := ContinuousLinearMap.fst ℝ (Vec n) (Vec n)
  have hfun : (fun q : Vec n × Vec n => a q.1) = a ∘ L := rfl
  rw [hfun, L.iteratedFDeriv_comp_right ha p (mod_cast le_top)]
  calc _ ≤ ‖iteratedFDeriv ℝ i a (L p)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i a (L p)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
          ContinuousLinearMap.norm_fst_le ℝ _ _
    _ = ‖iteratedFDeriv ℝ i a p.1‖ := mul_one _

/-- The derivatives of the velocity `(x, y) ↦ y` grow at most like `1 + |y|`. -/
private theorem norm_iteratedFDeriv_snd_le (i : ℕ) (p : Vec n × Vec n) :
    ‖iteratedFDeriv ℝ i (fun q : Vec n × Vec n => q.2) p‖ ≤ 1 + ‖p.2‖ := by
  rcases i with _ | l
  · rw [norm_iteratedFDeriv_zero]
    linarith
  · exact (norm_iteratedFDeriv_succ_continuousLinearMap_le
      (ContinuousLinearMap.snd ℝ (Vec n) (Vec n)) l p).trans
      ((ContinuousLinearMap.norm_snd_le ℝ (Vec n) (Vec n)).trans (by linarith [norm_nonneg p.2]))

/-- Faà di Bruno with polynomial weights: if the derivatives of order `≥ 1` of `f` grow at most
like `(1 + |y|)ᵐ`, then `‖Dⁱ(g ∘ f)(p)‖ ≤ K (1 + |y|)^{m i} C` whenever `C` bounds the
derivatives of order `≤ i` of `g` at `f p`. -/
private theorem norm_iteratedFDeriv_comp_le_of_growth {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}
    {f : Vec n × Vec n → F} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (hfb : ∀ l : ℕ, ∃ K : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ (l + 1) f p‖ ≤ K * (1 + ‖p.2‖) ^ m) (i : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Vec n × Vec n) (C : ℝ),
      (∀ l ≤ i, ‖iteratedFDeriv ℝ l g (f p)‖ ≤ C) →
        ‖iteratedFDeriv ℝ i (g ∘ f) p‖ ≤ K * (1 + ‖p.2‖) ^ (m * i) * C := by
  choose K hK using hfb
  set A : ℝ := 1 + ∑ l ∈ Finset.range i, |K l| with hA_def
  have hsum : 0 ≤ ∑ l ∈ Finset.range i, |K l| := Finset.sum_nonneg fun l _ => abs_nonneg (K l)
  have hA : 1 ≤ A := by linarith
  refine ⟨i ! * A ^ i, by positivity, fun p C hC => ?_⟩
  set D : ℝ := A * (1 + ‖p.2‖) ^ m with hD_def
  have hy : 1 ≤ 1 + ‖p.2‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hy)
  have hD : ∀ l, 1 ≤ l → l ≤ i → ‖iteratedFDeriv ℝ l f p‖ ≤ D ^ l := by
    intro l hl1 hli
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hj : j ∈ Finset.range i := Finset.mem_range.2 (by omega)
    have hKj : K j ≤ A := by
      have := Finset.single_le_sum (fun l (_ : l ∈ Finset.range i) => abs_nonneg (K l)) hj
      linarith [le_abs_self (K j)]
    calc ‖iteratedFDeriv ℝ (j + 1) f p‖ ≤ K j * (1 + ‖p.2‖) ^ m := hK j p
      _ ≤ D := by rw [hD_def]; gcongr
      _ ≤ D ^ (j + 1) := le_self_pow₀ hD1 (by omega)
  calc ‖iteratedFDeriv ℝ i (g ∘ f) p‖ ≤ i ! * C * D ^ i :=
        norm_iteratedFDeriv_comp_le hg hf (mod_cast le_top) p hC hD
    _ = i ! * A ^ i * (1 + ‖p.2‖) ^ (m * i) * C := by
        rw [hD_def, mul_pow, ← pow_mul]
        ring

/-- If the derivatives of `F` grow at most like `1 + |y|`, those of `|F|²` grow at most like
`(1 + |y|)²`. -/
private theorem norm_iteratedFDeriv_norm_sq_le {F : Vec n × Vec n → Vec n}
    (hF : ContDiff ℝ ∞ F)
    (hFb : ∀ i : ℕ, ∃ K : ℝ, ∀ p : Vec n × Vec n, ‖iteratedFDeriv ℝ i F p‖ ≤ K * (1 + ‖p.2‖))
    (l : ℕ) :
    ∃ K : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ l (fun p => ‖F p‖ ^ 2) p‖ ≤ K * (1 + ‖p.2‖) ^ 2 := by
  choose K hK using hFb
  refine ⟨∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * |K i| * |K (l - i)|, fun p => ?_⟩
  have hfun : (fun p => ‖F p‖ ^ 2) = fun p => innerSL ℝ (F p) (F p) := by
    funext p
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hK' : ∀ i, ‖iteratedFDeriv ℝ i F p‖ ≤ |K i| * (1 + ‖p.2‖) := fun i =>
    (hK i p).trans (by gcongr; exact le_abs_self _)
  rw [hfun]
  refine ((innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one hF hF p (mod_cast le_top)
    (norm_innerSL_le ℝ)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i F p‖ * ‖iteratedFDeriv ℝ (l - i) F p‖
      ≤ (l.choose i : ℝ) * (|K i| * (1 + ‖p.2‖)) * (|K (l - i)| * (1 + ‖p.2‖)) := by
        gcongr
        · exact hK' i
        · exact hK' (l - i)
    _ = (l.choose i : ℝ) * |K i| * |K (l - i)| * (1 + ‖p.2‖) ^ 2 := by ring

/-- `‖Dˡ(c f)‖ = |c| ‖Dˡ f‖`. -/
private theorem norm_iteratedFDeriv_const_mul {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (l : ℕ) (p : Vec n × Vec n) :
    ‖iteratedFDeriv ℝ l (fun p => c * f p) p‖ = |c| * ‖iteratedFDeriv ℝ l f p‖ := by
  rw [show (fun p => c * f p) = c • f from rfl,
    iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]

/-! ## The two factors of the centered profile -/

/-- The derivatives of `(x, y) ↦ b(x) + y` grow at most like `1 + |y|` when those of `b` are
bounded. -/
private theorem norm_iteratedFDeriv_add_fst_snd_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C) (i : ℕ) :
    ∃ K : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ i (fun p : Vec n × Vec n => b p.1 + p.2) p‖ ≤ K * (1 + ‖p.2‖) := by
  obtain ⟨Bi, hBi⟩ := hb_bdd i
  have hBi0 : 0 ≤ Bi := (norm_nonneg _).trans (hBi 0)
  refine ⟨Bi + 1, fun p => ?_⟩
  have hb1 : ContDiff ℝ ∞ fun p : Vec n × Vec n => b p.1 := hb.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : Vec n × Vec n => p.2 := contDiff_snd
  have hc1 : ContDiffAt ℝ (i : ℕ) (fun p : Vec n × Vec n => b p.1) p :=
    hb1.contDiffAt.of_le (mod_cast le_top)
  have hc2 : ContDiffAt ℝ (i : ℕ) (fun p : Vec n × Vec n => p.2) p :=
    hs.contDiffAt.of_le (mod_cast le_top)
  rw [fun_iteratedFDeriv_add_apply hc1 hc2]
  have h1 := (norm_iteratedFDeriv_comp_fst_le hb i p).trans (hBi p.1)
  have h2 := norm_iteratedFDeriv_snd_le i p
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Bi + (1 + ‖p.2‖) := add_le_add h1 h2
    _ ≤ (Bi + 1) * (1 + ‖p.2‖) := by nlinarith [norm_nonneg p.2]

/-- The derivatives of order `≥ 1` of the exponent `|y|²/2 − ν|b(x) + y|²/2` of `E` grow at
most like `(1 + |y|)²` when those of `b` are bounded. -/
private theorem norm_iteratedFDeriv_succ_exponent_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C)
    (ν : ℝ) (l : ℕ) :
    ∃ K : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ (l + 1)
        (fun p : Vec n × Vec n => 1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2) p‖ ≤
        K * (1 + ‖p.2‖) ^ 2 := by
  have hbF : ContDiff ℝ ∞ fun p : Vec n × Vec n => b p.1 + p.2 :=
    (hb.comp contDiff_fst).add contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : Vec n × Vec n => p.2 := contDiff_snd
  obtain ⟨K₁, hK₁⟩ := norm_iteratedFDeriv_norm_sq_le hs
    (fun i => ⟨1, fun p => (norm_iteratedFDeriv_snd_le i p).trans_eq (one_mul _).symm⟩) (l + 1)
  obtain ⟨K₂, hK₂⟩ := norm_iteratedFDeriv_norm_sq_le hbF
    (norm_iteratedFDeriv_add_fst_snd_le hb hb_bdd) (l + 1)
  refine ⟨1 / 2 * K₁ + |ν| / 2 * K₂, fun p => ?_⟩
  have hs1 : ContDiff ℝ ∞ fun p : Vec n × Vec n => 1 / 2 * ‖p.2‖ ^ 2 :=
    contDiff_const.mul (hs.norm_sq ℝ)
  have hs2 : ContDiff ℝ ∞ fun p : Vec n × Vec n => -ν / 2 * ‖b p.1 + p.2‖ ^ 2 :=
    contDiff_const.mul (hbF.norm_sq ℝ)
  have hc1 : ContDiffAt ℝ ((l + 1 : ℕ)) (fun p : Vec n × Vec n => 1 / 2 * ‖p.2‖ ^ 2) p :=
    hs1.contDiffAt.of_le (mod_cast le_top)
  have hc2 : ContDiffAt ℝ ((l + 1 : ℕ))
      (fun p : Vec n × Vec n => -ν / 2 * ‖b p.1 + p.2‖ ^ 2) p :=
    hs2.contDiffAt.of_le (mod_cast le_top)
  rw [fun_iteratedFDeriv_add_apply hc1 hc2]
  have h1 := norm_iteratedFDeriv_const_mul (hs.norm_sq ℝ) (1 / 2) (l + 1) p
  have h2 := norm_iteratedFDeriv_const_mul (hbF.norm_sq ℝ) (-ν / 2) (l + 1) p
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  rw [abs_div, abs_neg, abs_two] at h2
  calc _ ≤ _ := norm_add_le _ _
    _ = 1 / 2 * ‖iteratedFDeriv ℝ (l + 1) (fun p : Vec n × Vec n => ‖p.2‖ ^ 2) p‖ +
        |ν| / 2 * ‖iteratedFDeriv ℝ (l + 1) (fun p : Vec n × Vec n => ‖b p.1 + p.2‖ ^ 2) p‖ := by
      rw [h1, h2]
    _ ≤ 1 / 2 * (K₁ * (1 + ‖p.2‖) ^ 2) + |ν| / 2 * (K₂ * (1 + ‖p.2‖) ^ 2) := by
      gcongr
      · exact hK₁ p
      · exact hK₂ p
    _ = (1 / 2 * K₁ + |ν| / 2 * K₂) * (1 + ‖p.2‖) ^ 2 := by ring

/-- The derivatives of order `≥ 1` of the centering map `(x, y) ↦ (x, b(x) + y)` are bounded
when those of `b` are. -/
private theorem norm_iteratedFDeriv_succ_centering_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C)
    (l : ℕ) :
    ∃ K : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ (l + 1) (fun p : Vec n × Vec n => (p.1, b p.1 + p.2)) p‖ ≤
        K * (1 + ‖p.2‖) ^ 0 := by
  obtain ⟨Bl, hBl⟩ := hb_bdd (l + 1)
  refine ⟨1 + Bl, fun p => ?_⟩
  set L := ContinuousLinearMap.inr ℝ (Vec n) (Vec n) with hL_def
  have hb1 : ContDiff ℝ ∞ fun p : Vec n × Vec n => b p.1 := hb.comp contDiff_fst
  have e : (fun p : Vec n × Vec n => (p.1, b p.1 + p.2)) =
      (fun p : Vec n × Vec n => p) + L ∘ fun p : Vec n × Vec n => b p.1 := by
    funext p
    refine Prod.ext ?_ ?_
    · simp [hL_def]
    · simp [hL_def, add_comm]
  have hid : ContDiff ℝ ∞ fun p : Vec n × Vec n => p := contDiff_id
  have hc1 : ContDiffAt ℝ ((l + 1 : ℕ)) (fun p : Vec n × Vec n => p) p :=
    hid.contDiffAt.of_le (mod_cast le_top)
  have hc2 : ContDiffAt ℝ ((l + 1 : ℕ)) (L ∘ fun p : Vec n × Vec n => b p.1) p :=
    (L.contDiff.comp hb1).contDiffAt.of_le (mod_cast le_top)
  rw [e, iteratedFDeriv_add_apply hc1 hc2]
  have h1 : ‖iteratedFDeriv ℝ (l + 1) (fun p : Vec n × Vec n => p) p‖ ≤ 1 :=
    (norm_iteratedFDeriv_succ_continuousLinearMap_le
      (ContinuousLinearMap.id ℝ (Vec n × Vec n)) l p).trans ContinuousLinearMap.norm_id_le
  have h2 : ‖iteratedFDeriv ℝ (l + 1) (L ∘ fun p : Vec n × Vec n => b p.1) p‖ ≤ Bl := by
    calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (l + 1) (fun p : Vec n × Vec n => b p.1) p‖ :=
          L.norm_iteratedFDeriv_comp_left hb1.contDiffAt (mod_cast le_top)
      _ ≤ 1 * Bl := by
          gcongr
          · exact ContinuousLinearMap.norm_inr_le_one _ _ _
          · exact (norm_iteratedFDeriv_comp_fst_le hb (l + 1) p).trans (hBl p.1)
      _ = Bl := one_mul _
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 1 + Bl := add_le_add h1 h2
    _ = (1 + Bl) * (1 + ‖p.2‖) ^ 0 := by ring

/-- The exponent `|y|²/2 − ν|b(x) + y|²/2` of `E` is at most `(1 − ν)|y|²/2 + ν B |y|` when
`|b| ≤ B` and `ν ≥ 0`. -/
private theorem exponent_le {b : Vec n → Vec n} {B ν : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (hν : 0 ≤ ν)
    (p : Vec n × Vec n) :
    1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2 ≤
      (1 - ν) / 2 * ‖p.2‖ ^ 2 + ν * B * ‖p.2‖ := by
  have hsq := norm_add_sq_real (b p.1) p.2
  have hin := neg_abs_le (⟪b p.1, p.2⟫)
  have hab := abs_real_inner_le_norm (b p.1) p.2
  have hBy : ‖b p.1‖ * ‖p.2‖ ≤ B * ‖p.2‖ :=
    mul_le_mul_of_nonneg_right (hB p.1) (norm_nonneg _)
  have hlow : ‖p.2‖ ^ 2 - 2 * B * ‖p.2‖ ≤ ‖b p.1 + p.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖b p.1‖]
  nlinarith [mul_le_mul_of_nonneg_left hlow hν]

/-! ## Weighted products -/

/-- The weighted derivative `(1 + |y|)ᴺ ‖Dᵏ f‖` of a smooth function is continuous. -/
private theorem continuous_one_add_norm_pow_mul_norm_iteratedFDeriv {f : Vec n × Vec n → ℝ}
    (hf : ContDiff ℝ ∞ f) (N k : ℕ) :
    Continuous fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k f p‖ :=
  ((continuous_const.add (continuous_norm.comp continuous_snd)).pow N).mul
    (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm

/-- The weighted derivatives `(1 + |y|)ᴺ ‖Dᵏ(F₁ F₂)‖` of a product of smooth functions belong to
`𝓗 = L²(M dx dy)` if the derivatives of `F₁` are dominated by polynomial multiples of a weight
`W(y)` with `(1 + |y|)ᴺ W(y) ∈ 𝓗` for every `N`, and those of `F₂` grow at most polynomially. -/
private theorem memLp_mul_of_norm_iteratedFDeriv_le {F₁ F₂ : Vec n × Vec n → ℝ}
    {W : Vec n → ℝ} (h₁ : ContDiff ℝ ∞ F₁) (h₂ : ContDiff ℝ ∞ F₂)
    (hW : ∀ N : ℕ, MemLp (fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N * W p.2) 2
      gaussianPhaseMeasure)
    (hF₁ : ∀ i : ℕ, ∃ K : ℝ, ∃ m : ℕ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ i F₁ p‖ ≤ K * ((1 + ‖p.2‖) ^ m * W p.2))
    (hF₂ : ∀ j : ℕ, ∃ K : ℝ, ∃ m : ℕ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ j F₂ p‖ ≤ K * (1 + ‖p.2‖) ^ m) (N k : ℕ) :
    MemLp (fun p : Vec n × Vec n =>
      (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun p => F₁ p * F₂ p) p‖) 2
      gaussianPhaseMeasure := by
  choose K₁ m₁ hK₁ using hF₁
  choose K₂ m₂ hK₂ using hF₂
  have hs : ContDiff ℝ ∞ fun p => F₁ p * F₂ p := h₁.mul h₂
  have hL : MemLp (fun p : Vec n × Vec n => ∑ i ∈ Finset.range (k + 1),
      ((k.choose i : ℝ) * K₁ i * K₂ (k - i)) *
        ((1 + ‖p.2‖) ^ (N + m₁ i + m₂ (k - i)) * W p.2)) 2 gaussianPhaseMeasure :=
    memLp_finsetSum _ fun i _ => (hW _).const_mul _
  refine hL.of_le
    (continuous_one_add_norm_pow_mul_norm_iteratedFDeriv hs N k).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hw : 0 ≤ (1 + ‖p.2‖) ^ N := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (Real.le_norm_self _)
  calc (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun p => F₁ p * F₂ p) p‖
      ≤ (1 + ‖p.2‖) ^ N * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i F₁ p‖ * ‖iteratedFDeriv ℝ (k - i) F₂ p‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le h₁ h₂ p (mod_cast le_top)) hw
    _ ≤ (1 + ‖p.2‖) ^ N * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (K₁ i * ((1 + ‖p.2‖) ^ m₁ i * W p.2)) *
            (K₂ (k - i) * (1 + ‖p.2‖) ^ m₂ (k - i)) := by
        gcongr with i hi
        · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hK₁ i p))
        · exact hK₁ i p
        · exact hK₂ (k - i) p
    _ = ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * K₁ i * K₂ (k - i)) *
          ((1 + ‖p.2‖) ^ (N + m₁ i + m₂ (k - i)) * W p.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add, pow_add]
        ring

/-! ## The `𝒮_M` derivation -/

/-- **The weighted `L²` bounds of the `𝒮_M` derivation of Appendix A**
(`main-ndim-projection.tex`, l.5460–5481; graph nodes
`app:weighted-smoothness#centered-derivatives` and `#weighted-integrability`). They use only that
`b` is smooth with bounded derivatives of every order: if, for some `ν > 1/2`, every derivative of
`g(x, v) = e^{ν|v|²/2} ρ(x, v)`, in `x` and `v` jointly, is bounded on `ℝⁿ × ℝⁿ`, then
`(1 + |y|)ᴺ ‖Dᵏ φ‖ ∈ 𝓗 = L²(M dx dy)` for the centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)`
and every `N` and `k`. -/
theorem memLp_weight_mul_norm_iteratedFDeriv_centeredProfile {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C)
    {ρ : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ν : ℝ} (hν : 1 / 2 < ν)
    (hg : ∀ k : ℕ, ∃ C : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ k (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) p‖ ≤ C) (N k : ℕ) :
    MemLp (fun p : Vec n × Vec n =>
      (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k (centeredProfile b ρ) p‖) 2
      gaussianPhaseMeasure := by
  have hν0 : 0 ≤ ν := by linarith
  obtain ⟨B, hB'⟩ := hb_bdd 0
  have hB : ∀ x, ‖b x‖ ≤ B := fun x => by simpa only [norm_iteratedFDeriv_zero] using hB' x
  have hbF : ContDiff ℝ ∞ fun p : Vec n × Vec n => b p.1 + p.2 :=
    (hb.comp contDiff_fst).add contDiff_snd
  have hg_s : ContDiff ℝ ∞ fun q : Vec n × Vec n => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q :=
    (Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).div_const 2)).mul hρ
  have hΨ_s : ContDiff ℝ ∞ fun p : Vec n × Vec n => (p.1, b p.1 + p.2) :=
    contDiff_fst.prodMk hbF
  have hh_s : ContDiff ℝ ∞
      fun p : Vec n × Vec n => 1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2 :=
    (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).add (contDiff_const.mul (hbF.norm_sq ℝ))
  -- the Gaussian factor `E`
  have hE : ∀ i : ℕ, ∃ K : ℝ, ∃ m : ℕ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ i (fun p : Vec n × Vec n =>
        Real.exp (1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2)) p‖ ≤
        K * ((1 + ‖p.2‖) ^ m * Real.exp ((1 - ν) / 2 * ‖p.2‖ ^ 2 + ν * B * ‖p.2‖)) := by
    intro i
    obtain ⟨K, hK0, hK⟩ := norm_iteratedFDeriv_comp_le_of_growth Real.contDiff_exp hh_s 2
      (norm_iteratedFDeriv_succ_exponent_le hb hb_bdd ν) i
    refine ⟨K, 2 * i, fun p => ?_⟩
    have h1 := hK p _ fun l _ => (norm_iteratedFDeriv_exp l _).le
    refine h1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (exponent_le hB hν0 p))
      (mul_nonneg hK0 (by positivity))
  -- the factor `G = g ∘ Ψ`
  choose Cg hCg using hg
  have hCg0 : ∀ l, 0 ≤ Cg l := fun l => (norm_nonneg _).trans (hCg l 0)
  have hG : ∀ j : ℕ, ∃ K : ℝ, ∃ m : ℕ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ j (fun p : Vec n × Vec n =>
        Real.exp (ν * ‖b p.1 + p.2‖ ^ 2 / 2) * ρ (p.1, b p.1 + p.2)) p‖ ≤
        K * (1 + ‖p.2‖) ^ m := by
    intro j
    obtain ⟨K, -, hK⟩ := norm_iteratedFDeriv_comp_le_of_growth hg_s hΨ_s 0
      (norm_iteratedFDeriv_succ_centering_le hb hb_bdd) j
    refine ⟨K * ∑ l ∈ Finset.range (j + 1), Cg l, 0 * j, fun p => ?_⟩
    have h1 := hK p (∑ l ∈ Finset.range (j + 1), Cg l) fun l hl =>
      (hCg l _).trans (Finset.single_le_sum (fun l' _ => hCg0 l')
        (Finset.mem_range.2 (by omega)))
    refine h1.trans_eq ?_
    ring
  have hEG := memLp_mul_of_norm_iteratedFDeriv_le
    (W := fun y => Real.exp ((1 - ν) / 2 * ‖y‖ ^ 2 + ν * B * ‖y‖))
    (Real.contDiff_exp.comp hh_s) (hg_s.comp hΨ_s)
    (fun N => memLp_one_add_norm_pow_mul_exp hν (ν * B) N) hE hG N k
  -- the identity `φ = (2π)^{n/2} E G`
  have hid : centeredProfile b ρ = fun p : Vec n × Vec n =>
      ((2 * Real.pi) ^ (-(n : ℝ) / 2))⁻¹ *
        ((Real.exp ∘ fun p : Vec n × Vec n =>
            1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2) p *
          ((fun q : Vec n × Vec n => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) ∘
            fun p : Vec n × Vec n => (p.1, b p.1 + p.2)) p) := by
    funext p
    have hsum : 1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2 + ν * ‖b p.1 + p.2‖ ^ 2 / 2 +
        -‖p.2‖ ^ 2 / 2 = 0 := by ring
    have hexp : Real.exp (1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2) *
        Real.exp (ν * ‖b p.1 + p.2‖ ^ 2 / 2) * Real.exp (-‖p.2‖ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, hsum, Real.exp_zero]
    rw [centeredProfile, maxwellian, div_eq_mul_inv, mul_inv,
      ← eq_inv_of_mul_eq_one_left hexp]
    simp only [Function.comp_apply]
    ring
  have hweight : (fun p : Vec n × Vec n =>
      (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k (centeredProfile b ρ) p‖) =
      fun p => |((2 * Real.pi) ^ (-(n : ℝ) / 2))⁻¹| * ((1 + ‖p.2‖) ^ N *
        ‖iteratedFDeriv ℝ k (fun p => (Real.exp ∘ fun p : Vec n × Vec n =>
            1 / 2 * ‖p.2‖ ^ 2 + -ν / 2 * ‖b p.1 + p.2‖ ^ 2) p *
          ((fun q : Vec n × Vec n => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) ∘
            fun p : Vec n × Vec n => (p.1, b p.1 + p.2)) p) p‖) := by
    funext p
    rw [hid, norm_iteratedFDeriv_const_mul ((Real.contDiff_exp.comp hh_s).mul (hg_s.comp hΨ_s))]
    ring
  rw [hweight]
  exact hEG.const_mul _

/-- **The centered profile of a Gaussian-weighted density belongs to `𝒮_M`** (the `𝒮_M`
derivation of Appendix A, `main-ndim-projection.tex`, l.5452–5482; graph nodes
`app:weighted-smoothness#centered-derivatives`, `#weighted-integrability` and `#phi-in-SM`). Let
`b` be smooth and `ℤⁿ`-periodic and `ρ` smooth and `ℤⁿ`-periodic in the position. If, for some
`ν > 1/2`, every derivative of `g(x, v) = e^{ν|v|²/2} ρ(x, v)`, in `x` and `v` jointly, is bounded
on `ℝⁿ × ℝⁿ`, then `φ(x, y) = ρ(x, b(x) + y) / M(y)` belongs to `𝒮_M` (`def:SM`,
l.1592–1597). -/
theorem memSM_centeredProfile_of_exp_mul_bounded {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ρ : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_per : IsPeriodicInPosition ρ) {ν : ℝ} (hν : 1 / 2 < ν)
    (hg : ∀ k : ℕ, ∃ C : ℝ, ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ k (fun q => Real.exp (ν * ‖q.2‖ ^ 2 / 2) * ρ q) p‖ ≤ C) :
    MemSM (centeredProfile b ρ) := by
  have hbF : ContDiff ℝ ∞ fun p : Vec n × Vec n => b p.1 + p.2 :=
    (hb.comp contDiff_fst).add contDiff_snd
  have hb_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C := fun k => by
    obtain ⟨C, -, hC⟩ := hb_per.exists_norm_iteratedFDeriv_le hb k
    exact ⟨C, hC⟩
  refine ⟨?_, fun z x v => ?_, memLp_weight_mul_norm_iteratedFDeriv_centeredProfile hb hb_bdd
    hρ hν hg⟩
  · exact (hρ.comp (contDiff_fst.prodMk hbF)).div (contDiff_maxwellian.comp contDiff_snd)
      fun p => (maxwellian_pos p.2).ne'
  · simp only [centeredProfile, hb_per z x, hρ_per z x]

end StationaryKFP
