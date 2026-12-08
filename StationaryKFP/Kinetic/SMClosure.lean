/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Torus.Bounded

/-!
# Closure properties of the class `𝒮_M`

The class `𝒮_M` of Definition `def:SM` (`main-ndim-projection.tex`, commit `1f1676f`,
l.1590–1597) is a real vector space (`MemSM.add`, `MemSM.neg`, `MemSM.sub`, `MemSM.const_mul`),
and it contains every smooth periodic function of the position alone (`memSM_fun_fst`).

These are the routine facts behind the claim of l.2135–2136 that, since `h, R ∈ 𝒮_M`, all
`x`-differentiations and polynomial velocity moment pairings of `sec:conditional-stationary-flux`
are classical: they put the splitting `q = Π h`, `r = (I − Π) h` of `eq:flux-defect`
(l.2117–2125), seen as functions on `𝕋ⁿ × ℝⁿ`, back into `𝒮_M`
(`StationaryKFP.Kinetic.ProjectionRegularity`).

The derivative bounds are `‖Dᵏ(f + g)‖ ≤ ‖Dᵏ f‖ + ‖Dᵏ g‖`, `‖Dᵏ(−f)‖ = ‖Dᵏ f‖` and
`‖Dᵏ(c f)‖ = |c| ‖Dᵏ f‖`. For `a(x)` smooth and periodic, `Dᵏ(a ∘ fst) = Dᵏ a ∘ fst` is bounded by
the sup of `‖Dᵏ a‖` over `𝕋ⁿ`, and `(1 + |y|)ᴺ` belongs to `𝓗 = L²(M dx dy)` because the Gaussian
moments are finite and the torus has finite volume.

This is infrastructure, not a graph node.
-/

public section

open MeasureTheory Filter
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- The weighted derivative `(1 + |y|)ᴺ ‖Dᵏ f‖` of a smooth function is continuous. -/
private theorem continuous_weight_mul_norm_iteratedFDeriv {f : Vec n × Vec n → ℝ}
    (hf : ContDiff ℝ ∞ f) (N k : ℕ) :
    Continuous fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k f p‖ :=
  ((continuous_const.add (continuous_norm.comp continuous_snd)).pow N).mul
    (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm

/-- The velocity weight `(1 + |y|)ᴺ` belongs to `𝓗 = L²(M dx dy)`. -/
private theorem memLp_one_add_norm_pow (N : ℕ) :
    MemLp (fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N) 2 gaussianPhaseMeasure := by
  have hM : Continuous (maxwellian : Vec n → ℝ) := contDiff_maxwellian.continuous
  have hmeas : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
    ENNReal.measurable_ofReal.comp (hM.measurable.comp measurable_snd)
  have hcont : Continuous fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N := by fun_prop
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable,
    integrable_withDensity_iff hmeas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    phaseVolume_eq_torusVolume_prod]
  refine ((integrable_const (1 : ℝ)).mul_prod
    (integrable_one_add_norm_pow_mul_maxwellian (n := n) (2 * N))).congr
    (Eventually.of_forall fun p => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos p.2).le]
  ring

/-- **`𝒮_M` is closed under addition** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex` that the computations on `𝒮_M` are classical; `def:SM`,
l.1590–1597). -/
theorem MemSM.add {f g : Vec n × Vec n → ℝ} (hf : MemSM f) (hg : MemSM g) :
    MemSM (fun p => f p + g p) := by
  obtain ⟨hfs, hfp, hfL⟩ := hf
  obtain ⟨hgs, hgp, hgL⟩ := hg
  have hs : ContDiff ℝ ∞ fun p => f p + g p := hfs.add hgs
  refine ⟨hs, fun z x v => by simp only [hfp z x v, hgp z x v], fun N k => ?_⟩
  refine ((hfL N k).add (hgL N k)).of_le
    (continuous_weight_mul_norm_iteratedFDeriv hs N k).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hw : 0 ≤ (1 + ‖p.2‖) ^ N := by positivity
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    fun_iteratedFDeriv_add_apply (hfs.contDiffAt.of_le (mod_cast le_top))
      (hgs.contDiffAt.of_le (mod_cast le_top)), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw

/-- **`𝒮_M` is closed under negation** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex`; `def:SM`, l.1590–1597). -/
theorem MemSM.neg {f : Vec n × Vec n → ℝ} (hf : MemSM f) : MemSM (fun p => -f p) := by
  obtain ⟨hfs, hfp, hfL⟩ := hf
  refine ⟨hfs.neg, fun z x v => by simp only [hfp z x v], fun N k => ?_⟩
  rw [show (fun p => -f p) = -f from rfl, iteratedFDeriv_neg]
  simpa only [Pi.neg_apply, norm_neg] using hfL N k

/-- **`𝒮_M` is closed under subtraction** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex`, used for `r = (I − Π) h` of `eq:flux-defect`, l.2117–2125;
`def:SM`, l.1590–1597). -/
theorem MemSM.sub {f g : Vec n × Vec n → ℝ} (hf : MemSM f) (hg : MemSM g) :
    MemSM (fun p => f p - g p) := by
  have h : (fun p => f p - g p) = fun p => f p + -g p := funext fun p => sub_eq_add_neg _ _
  rw [h]
  exact hf.add hg.neg

/-- **`𝒮_M` is closed under multiplication by constants** (infrastructure for the claim of
l.2135–2136 of `main-ndim-projection.tex`; `def:SM`, l.1590–1597). -/
theorem MemSM.const_mul {f : Vec n × Vec n → ℝ} (hf : MemSM f) (c : ℝ) :
    MemSM (fun p => c * f p) := by
  obtain ⟨hfs, hfp, hfL⟩ := hf
  refine ⟨contDiff_const.mul hfs, fun z x v => by simp only [hfp z x v], fun N k => ?_⟩
  have hD : ∀ p, iteratedFDeriv ℝ k (c • f) p = c • iteratedFDeriv ℝ k f p := fun p =>
    iteratedFDeriv_const_smul_apply (hfs.contDiffAt.of_le (mod_cast le_top))
  have heq : (fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k (c • f) p‖) =
      fun p => |c| * ((1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k f p‖) := funext fun p => by
    rw [hD, norm_smul, Real.norm_eq_abs]
    ring
  rw [show (fun p => c * f p) = c • f from rfl, heq]
  exact (hfL N k).const_mul |c|

/-- **Smooth periodic functions of the position belong to `𝒮_M`** (infrastructure for the claim
of l.2135–2136 of `main-ndim-projection.tex`, used for `q = Π h` of `eq:flux-defect`,
l.2117–2125, regarded as a function independent of `y` as in l.1088; `def:SM`, l.1590–1597): if
`a` is smooth and `ℤⁿ`-periodic, then `(x, y) ↦ a(x)` is in `𝒮_M`. -/
theorem memSM_fun_fst {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    MemSM (fun p : Vec n × Vec n => a p.1) := by
  set L := ContinuousLinearMap.fst ℝ (Vec n) (Vec n)
  have hfun : (fun p : Vec n × Vec n => a p.1) = a ∘ L := rfl
  have hs : ContDiff ℝ ∞ fun p : Vec n × Vec n => a p.1 := ha.comp contDiff_fst
  refine ⟨hs, fun z x _ => ha_per z x, fun N k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := ha_per.exists_norm_iteratedFDeriv_le ha k
  refine ((memLp_one_add_norm_pow N).const_mul C).of_le
    (continuous_weight_mul_norm_iteratedFDeriv hs N k).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hD : ‖iteratedFDeriv ℝ k (fun p : Vec n × Vec n => a p.1) p‖ ≤ C := by
    rw [hfun, L.iteratedFDeriv_comp_right ha p (mod_cast le_top)]
    calc _ ≤ ‖iteratedFDeriv ℝ k a (L p)‖ * ∏ _ : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ C * 1 :=
          mul_le_mul (hC _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
            ContinuousLinearMap.norm_fst_le ℝ _ _) (by positivity) hC0
      _ = C := mul_one C
  have hw : 0 ≤ (1 + ‖p.2‖) ^ N := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_left hD hw

end StationaryKFP
