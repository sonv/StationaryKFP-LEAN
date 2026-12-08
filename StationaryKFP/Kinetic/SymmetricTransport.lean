/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Approximation.TransportCompact
import all StationaryKFP.Gaussian.Moments  -- for its private polynomial-growth lemmas
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.DifferentiatedEnergy
import StationaryKFP.Kinetic.ProjectionRegularity

/-!
# The symmetric transport identity

Step 3 ("Symmetric transport identity") of the proof of `lem:basic-stationary-macro-micro` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:basic-stationary-macro-micro#symmetric-transport`, l.2350–2380). For `h ∈ 𝒮_M`, write
`h = q + r` with `q = Π h` and `r = (I − Π) h`, as in `eq:flux-defect` (l.2117–2125). In Lean,
`q = maxwellianProjection h` is a function of `x` alone, and `r` is
`fun p => h p - maxwellianProjection h p.1`. Let `W = y·𝓑` with `𝓑 = (D_x b)(b + y)` be the
transport weight of `eq:B-W-def` (l.1120–1124).

- `maxwellianProjection_transportWeight`: `Π W = ∇ₓ·b`, the display at l.2354–2370 up to its
  last step. It holds for every `b` and every `x`; where `b` is not differentiable both sides
  vanish.
- `maxwellianProjection_transportWeight_eq_zero`: `Π W = 0` for an incompressible `b`, the last
  step `∇ₓ·b = 0` of that display (l.2366–2368).
- `integral_transportOperator_mul_self_eq_split`: the identity `eq:T-h-qr-r2` (l.2371–2380),
  `⟨𝒯h, h⟩_𝓗 = ∫ W q r M dx dy + ½ ∫ W r² M dx dy`.

`Π W` is computed as at l.2356–2366. Since `𝓑 = c + (D_x b) y` with `c = (D_x b) b`,
`W = y·c + ∑ᵢ ∑ⱼ (D_x b)ᵢⱼ yᵢ yⱼ`, and the Gaussian moments `∫ yᵢ M dy = 0` and
`∫ yᵢ yⱼ M dy = δᵢⱼ` of graph node `ext:gaussian-moments` give `Π W = ∑ᵢ (D_x b)ᵢᵢ = ∇ₓ·b`. These
two moments are the source's `∫ yᵢ (bⱼ + yⱼ) M dy = δᵢⱼ` (l.2362).

The identity applies `eq:T-symmetric-part` (`integral_transportOperator_mul_self`, l.1196–1202)
with `f = h = q + r` (l.2351–2352) and expands `W h² = W q² + 2 W q r + W r²`. The pure
`q²`-term vanishes (l.2371): by Fubini's theorem for `M(y) dx dy = dx ⊗ M(y) dy`,
`∫ W q² M dx dy = ∫ q² Π W dx = 0`. The premise of `eq:T-symmetric-part` is that `⟨𝒯h, h⟩_𝓗`
and `∫ W h² M dx dy` converge (l.1181). It holds, and so do the three integrals of the expansion,
because these are polynomial velocity moment pairings on `𝒮_M`, which l.2135–2136 calls
classical: `⟨𝒯h, h⟩_𝓗` converges by `integrable_transportOperator_mul_self`, and `W f g` is
integrable for `f, g ∈ 𝒮_M`, since `|W| ≤ C (1 + |y|)²` (`eq:B-W-bounds`, l.1174–1180) and
`(1 + |y|)² f, g ∈ 𝓗`. Here `q, r ∈ 𝒮_M` (`MemSM.maxwellianProjection_fst`,
`MemSM.sub_maxwellianProjection_fst`). The identity uses neither the stationary equation nor `ε`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## The Gaussian average of `W` -/

/-- A linear map on `ℝⁿ` in coordinates: `L y = ∑ⱼ yⱼ L eⱼ`. -/
private theorem clm_apply_eq_sum_smul_single (L : Vec n →L[ℝ] Vec n) (y : Vec n) :
    L y = ∑ j, y j • L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
  simp [map_sum]

/-- The quadratic form of a linear map `L` on `ℝⁿ` in coordinates,
`y·L y = ∑ᵢ ∑ⱼ yᵢ yⱼ (L eⱼ)ᵢ`. -/
private theorem inner_apply_self_eq_sum (L : Vec n →L[ℝ] Vec n) (y : Vec n) :
    ⟪y, L y⟫ = ∑ i, ∑ j, y i * y j * L (EuclideanSpace.single j 1) i := by
  have h (j : Fin n) : ⟪y, y j • L (EuclideanSpace.single j 1)⟫ =
      ∑ i, y i * y j * L (EuclideanSpace.single j 1) i := by
    rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [clm_apply_eq_sum_smul_single, inner_sum, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_comm]

/-- `y·L(c + y) M = (y·L c) M + ∑ᵢ ∑ⱼ (L eⱼ)ᵢ yᵢ yⱼ M` for a linear map `L` on `ℝⁿ`. -/
private theorem inner_apply_add_mul_maxwellian_eq (L : Vec n →L[ℝ] Vec n) (c y : Vec n) :
    ⟪y, L (c + y)⟫ * maxwellian y = ⟪y, L c⟫ * maxwellian y
      + ∑ i, ∑ j, L (EuclideanSpace.single j 1) i * (y i * y j * maxwellian y) := by
  rw [map_add, inner_add_right, inner_apply_self_eq_sum, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `y ↦ y·v` grows at most linearly. -/
private theorem polyGrowth_inner_right (v : Vec n) : PolyGrowth fun y : Vec n => ⟪y, v⟫ := by
  refine ⟨continuous_id.inner continuous_const, 1, ‖v‖, fun y => ?_⟩
  calc |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
    _ ≤ ‖v‖ * (1 + ‖y‖) ^ 1 := by nlinarith [norm_nonneg y, norm_nonneg v]

/-- The Gaussian average of `y·L(c + y)` is the trace of the linear map `L`,
`∫ y·L(c + y) M dy = ∑ᵢ (L eᵢ)ᵢ`, by the moments `∫ yᵢ M dy = 0` and `∫ yᵢ yⱼ M dy = δᵢⱼ` of
graph node `ext:gaussian-moments`: the computation at l.2358–2364. -/
private theorem integral_inner_apply_add_mul_maxwellian (L : Vec n →L[ℝ] Vec n) (c : Vec n) :
    ∫ y : Vec n, ⟪y, L (c + y)⟫ * maxwellian y = ∑ i, L (EuclideanSpace.single i 1) i := by
  have h₁ : Integrable fun y : Vec n => ⟪y, L c⟫ * maxwellian y :=
    (polyGrowth_inner_right _).integrable
  have h₂ (i j : Fin n) : Integrable fun y : Vec n => y i * y j * maxwellian y :=
    ((PolyGrowth.coord i).mul (.coord j)).integrable
  have h₃ (i : Fin n) : Integrable fun y : Vec n =>
      ∑ j, L (EuclideanSpace.single j 1) i * (y i * y j * maxwellian y) :=
    integrable_finsetSum _ fun j _ => (h₂ i j).const_mul _
  have z₁ : ∫ y : Vec n, ⟪y, L c⟫ * maxwellian y = 0 :=
    integral_mul_maxwellian_of_odd (F := fun y => ⟪y, L c⟫) fun y => inner_neg_left y _
  have z₂ (i : Fin n) :
      ∫ y : Vec n, ∑ j, L (EuclideanSpace.single j 1) i * (y i * y j * maxwellian y) =
        L (EuclideanSpace.single i 1) i := by
    rw [integral_finsetSum _ fun j _ => (h₂ i j).const_mul _]
    simp only [integral_const_mul, integral_coord_mul_coord_mul_maxwellian, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [integral_congr_ae (ae_of_all _ (inner_apply_add_mul_maxwellian_eq L c)),
    integral_add h₁ (integrable_finsetSum _ fun i _ => h₃ i), z₁, zero_add,
    integral_finsetSum _ fun i _ => h₃ i]
  simp only [z₂]

/-- **The Gaussian average of the transport weight** (graph node
`lem:basic-stationary-macro-micro#symmetric-transport`; the display at l.2354–2370 of
`main-ndim-projection.tex` up to its last step, with `W = y·(D_x b)(b + y)` from `eq:B-W-def`,
l.1120–1124): `Π W = ∑ᵢ ∂_{x_i} bᵢ = ∇ₓ·b`, by the Gaussian moments
`∫ yᵢ (bⱼ + yⱼ) M dy = δᵢⱼ`. It holds for every `b` and every `x`. -/
theorem maxwellianProjection_transportWeight (b : Vec n → Vec n) (x : Vec n) :
    maxwellianProjection (transportWeight b) x = divergence b x :=
  integral_inner_apply_add_mul_maxwellian (fderiv ℝ b x) (b x)

/-- **`Π W = 0`** (graph node `lem:basic-stationary-macro-micro#symmetric-transport`; the
display at l.2354–2370 of `main-ndim-projection.tex`, whose last step, l.2366–2368, is
`∇ₓ·b = 0`): for an incompressible `b`, the transport weight `W = y·(D_x b)(b + y)` of
`eq:B-W-def` (l.1120–1124) has zero Gaussian average. -/
theorem maxwellianProjection_transportWeight_eq_zero {b : Vec n → Vec n}
    (hb_div : ∀ x, divergence b x = 0) (x : Vec n) :
    maxwellianProjection (transportWeight b) x = 0 := by
  rw [maxwellianProjection_transportWeight, hb_div x]

/-! ## The splitting `h = q + r` -/

/-- `W` is continuous for a smooth drift `b`. -/
private theorem continuous_transportWeight_of_contDiff {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) : Continuous (transportWeight b) := by
  have hDb : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  have hB : Continuous (transportCoeff b) :=
    (hDb.comp continuous_fst).clm_apply ((hb.continuous.comp continuous_fst).add continuous_snd)
  exact continuous_snd.inner hB

/-- For `f, g ∈ 𝒮_M`, `W f g` is integrable against `M(y) dx dy`, since `|W| ≤ C (1 + |y|)²`
(`eq:B-W-bounds`) and `(1 + |y|)² f, g ∈ 𝓗`: a polynomial velocity moment pairing on `𝒮_M`
(l.2135–2136). -/
private theorem integrable_transportWeight_mul_mul {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {f g : Vec n × Vec n → ℝ} (hf : MemSM f) (hg : MemSM g) :
    Integrable (fun p => transportWeight b p * f p * g p) gaussianPhaseMeasure := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 0
  simp only [norm_iteratedFDeriv_zero] at hC
  have hf2 : MemLp (fun p => (1 + ‖p.2‖) ^ 2 * ‖f p‖) 2 gaussianPhaseMeasure := by
    simpa using hf.2.2 2 0
  have hg0 : MemLp (fun p => ‖g p‖) 2 gaussianPhaseMeasure := by simpa using hg.2.2 0 0
  refine ((hf2.integrable_mul hg0).const_mul C).mono'
    (((continuous_transportWeight_of_contDiff hb).mul hf.1.continuous).mul
      hg.1.continuous).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have hW : ‖transportWeight b p‖ ≤ C * (1 + ‖p.2‖) ^ 2 := hC p.1 p.2
  simp only [Pi.mul_apply, norm_mul]
  calc ‖transportWeight b p‖ * ‖f p‖ * ‖g p‖ ≤ C * (1 + ‖p.2‖) ^ 2 * ‖f p‖ * ‖g p‖ := by
        gcongr
    _ = C * ((1 + ‖p.2‖) ^ 2 * ‖f p‖ * ‖g p‖) := by ring

/-- **The symmetric transport identity `eq:T-h-qr-r2`** (graph node
`lem:basic-stationary-macro-micro#symmetric-transport`; `main-ndim-projection.tex`
l.2350–2380, the identity at l.2371–2380): for a smooth, `ℤⁿ`-periodic, incompressible `b` and
`h ∈ 𝒮_M`, split as `q = Π h` and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125),
`⟨𝒯h, h⟩_𝓗 = ∫ W q r M dx dy + ½ ∫ W r² M dx dy`, where `W = y·(D_x b)(b + y)` (`eq:B-W-def`,
l.1120–1124). It is `eq:T-symmetric-part` (l.1196–1202) with `f = h = q + r`; the pure
`q²`-term vanishes because `Π W = 0`. -/
theorem integral_transportOperator_mul_self_eq_split {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    ∫ p, transportOperator b h p * h p ∂gaussianPhaseMeasure =
      ∫ p, transportWeight b p * maxwellianProjection h p.1
            * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure
        + (1 / 2) * ∫ p, transportWeight b p * (h p - maxwellianProjection h p.1) ^ 2
            ∂gaussianPhaseMeasure := by
  have hq := hh.maxwellianProjection_fst
  have hr := hh.sub_maxwellianProjection_fst
  have hqq := integrable_transportWeight_mul_mul hb hb_per hq hq
  have hqr := integrable_transportWeight_mul_mul hb hb_per hq hr
  have hr2 : Integrable (fun p => transportWeight b p * (h p - maxwellianProjection h p.1) ^ 2)
      gaussianPhaseMeasure :=
    (integrable_transportWeight_mul_mul hb hb_per hr hr).congr
      (ae_of_all _ fun p => by ring)
  have hh2 : Integrable (fun p => transportWeight b p * h p ^ 2) gaussianPhaseMeasure :=
    (integrable_transportWeight_mul_mul hb hb_per hh hh).congr (ae_of_all _ fun p => by ring)
  -- The pure `q²`-term: `∫ W q² M dx dy = ∫ q² Π W dx = 0`, by Fubini.
  have hzero : ∫ p, transportWeight b p * maxwellianProjection h p.1
      * maxwellianProjection h p.1 ∂gaussianPhaseMeasure = 0 := by
    have hx (x : Vec n) : ∫ y, transportWeight b (x, y) * maxwellianProjection h x
        * maxwellianProjection h x ∂gaussianVelocityMeasure = 0 := by
      rw [integral_mul_const, integral_mul_const,
        ← maxwellianProjection_eq_integral_gaussianVelocityMeasure,
        maxwellianProjection_transportWeight_eq_zero hb_div, zero_mul, zero_mul]
    rw [gaussianPhaseMeasure_eq_torusVolume_prod] at hqq ⊢
    rw [integral_prod _ hqq]
    simp only [hx, integral_zero]
  have hexp (p : Vec n × Vec n) : transportWeight b p * h p ^ 2 =
      transportWeight b p * maxwellianProjection h p.1 * maxwellianProjection h p.1
        + 2 * (transportWeight b p * maxwellianProjection h p.1
          * (h p - maxwellianProjection h p.1))
        + transportWeight b p * (h p - maxwellianProjection h p.1) ^ 2 := by
    ring
  rw [integral_transportOperator_mul_self hb hb_per hh.1 hh.2.1
      (integrable_transportOperator_mul_self hb hb_per hh) hh2,
    integral_congr_ae (ae_of_all _ hexp), integral_add (hqq.fun_add (hqr.const_mul 2)) hr2,
    integral_add hqq (hqr.const_mul 2), integral_const_mul, hzero]
  ring

end StationaryKFP
