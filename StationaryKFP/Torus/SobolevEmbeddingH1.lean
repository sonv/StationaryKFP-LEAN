/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.SobolevEmbedding
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.AESubsequence

/-!
# The Sobolev embedding on `H¹(𝕋ⁿ)`

The source is `main-ndim-projection.tex` at commit `1f1676f`. The `H¹` clause of the
external input `ext:sobolev-embedding-torus` (`eq:mu-def`, `eq:sobolev-chi`, l.1682–1700),
as the limit of `exists_eLpNorm_sq_le_sobolev` along the approximants of the density lemma
(`Torus/H1Density`, ruling R6), with the same constant: the left side by Fatou's lemma along an
a.e. subsequence (`exists_strictMono_ae_tendsto_of_torusL2Norm`,
`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm`), the right side by continuity of `eLpNorm`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The targets -/

/-- **The Sobolev embedding on `H¹`** (graph node `ext:sobolev-embedding-torus`, `eq:mu-def` and
`eq:sobolev-chi`, l.1682–1700): for `n ≥ 2` there is `C_n` with
`‖f‖²_{L^{2μ}} ≤ C_n (‖Df‖²_{L²} + ‖f‖²_{L²})` for every `f ∈ H¹(𝕋ⁿ)`, with the paper's exponent
`μ` (`sobolevExponent`; `μ > 1` is `one_lt_sobolevExponent`). The `H¹` form of
`exists_eLpNorm_sq_le_sobolev` (`Torus/SobolevEmbedding`). Route: the left side is an `L^{2μ}`
norm, so the limit uses an a.e. subsequence of the density lemma's approximants
(`exists_strictMono_ae_tendsto_of_torusL2Norm`, `Torus/AESubsequence`) and Fatou's lemma
(`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm`); the right side converges by the continuity of
`eLpNorm` (`Torus/H1Limits`). -/
theorem exists_eLpNorm_sq_le_sobolev_h1 (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, ∀ (f : Vec n → ℝ) (Df : Vec n → Vec n), IsPeriodicH1With f Df →
      eLpNorm f (ENNReal.ofReal (2 * sobolevExponent n)) torusVolume ^ 2 ≤
        C * (torusL2Norm Df ^ 2 + torusL2Norm f ^ 2) := by
  obtain ⟨C, hsm⟩ := exists_eLpNorm_sq_le_sobolev hn
  refine ⟨C, fun f Df hf => ?_⟩
  obtain ⟨v, hv, hv_per, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hf
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  obtain ⟨ns, hns, hae⟩ := exists_strictMono_ae_tendsto_of_torusL2Norm h0
  set p := ENNReal.ofReal (2 * sobolevExponent n)
  -- the right side converges
  have hA := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h0
  have hB := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h1
  have hR : Tendsto (fun N => (C : ℝ≥0∞) * (torusL2Norm (∇ (v N)) ^ 2 + torusL2Norm (v N) ^ 2))
      atTop (𝓝 (C * (torusL2Norm Df ^ 2 + torusL2Norm f ^ 2))) :=
    ENNReal.Tendsto.const_mul ((((ENNReal.continuous_pow 2).tendsto _).comp hB).add
      (((ENNReal.continuous_pow 2).tendsto _).comp hA)) (Or.inr ENNReal.coe_ne_top)
  -- Fatou along the a.e. subsequence, for the square root of the bound
  set R : ℝ≥0∞ := C * (torusL2Norm Df ^ 2 + torusL2Norm f ^ 2)
  have hsq : ∀ N, eLpNorm (v N) p torusVolume ≤
      ((C : ℝ≥0∞) * (torusL2Norm (∇ (v N)) ^ 2 + torusL2Norm (v N) ^ 2)) ^ (1 / 2 : ℝ) := by
    intro N
    have h := hsm (v N) ((hv N).of_le (by simp)) (hv_per N)
    calc eLpNorm (v N) p torusVolume = (eLpNorm (v N) p torusVolume ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)
  have hR' : Tendsto (fun i => ((C : ℝ≥0∞) * (torusL2Norm (∇ (v (ns i))) ^ 2 +
      torusL2Norm (v (ns i)) ^ 2)) ^ (1 / 2 : ℝ)) atTop (𝓝 (R ^ (1 / 2 : ℝ))) :=
    ((ENNReal.continuous_rpow_const.tendsto _).comp hR).comp hns.tendsto_atTop
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p)
    (fun i => ((hv (ns i)).continuous).aestronglyMeasurable) f hf.2.2.1.aestronglyMeasurable hae
  have hle : eLpNorm f p torusVolume ≤ R ^ (1 / 2 : ℝ) := by
    refine hfatou.trans ?_
    rw [← hR'.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun i => hsq (ns i))
  calc eLpNorm f p torusVolume ^ 2 ≤ (R ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = R := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

end StationaryKFP
