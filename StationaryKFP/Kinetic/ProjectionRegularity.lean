/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Kinetic.SMClosure
public import StationaryKFP.Approximation.Basic
public import StationaryKFP.Approximation.Commutator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.ParametricIntegral
import StationaryKFP.Kinetic.FiberDomination
import StationaryKFP.Kinetic.PositionDerivative

/-!
# Regularity of the Maxwellian projection on `𝒮_M`

For `h` in the class `𝒮_M` of Definition `def:SM` (`main-ndim-projection.tex`, commit `1f1676f`,
l.1590–1597), the Maxwellian projection `Π h(x) = ∫ h(x, y) M(y) dy` of l.1082–1094 is a smooth
`ℤⁿ`-periodic function of the position, and its position derivatives are the projections of the
position derivatives of `h`: `∂_{x_k} Π h = Π ∂_{x_k} h`. Consequently both parts
`q = Π h` and `r = (I − Π) h` of the splitting in `eq:flux-defect` (l.2117–2125), regarded as
functions on `𝕋ⁿ × ℝⁿ`, belong to `𝒮_M` again.

These are the `x`-differentiations of velocity moments that l.2135–2136 calls classical ("Since
`h, R ∈ 𝒮_M`, all integrations by parts, `x`-differentiations, and polynomial velocity moment
pairings below are classical"), for `q = Π h` and `r = (I − Π) h`.

- `IsPeriodicInPosition.isPeriodic_maxwellianProjection`: `Π f` is periodic when `f` is periodic
  in the position;
- `MemSM.hasFDerivAt_maxwellianProjection`: `D Π h(x) = ∫ M(y) Dₓ h(x, y) dy`, differentiation
  under the integral sign (`hasFDerivAt_integral_mul_maxwellian`), dominated by the fiber bounds
  of `MemSM.exists_iteratedFDeriv_le`;
- `MemSM.fderiv_maxwellianProjection_apply`: `∂_{x_k} Π h = Π ∂_{x_k} h`;
- `MemSM.contDiff_maxwellianProjection`: `Π h` is smooth, by induction on the order, since
  `∂_{x_k} h ∈ 𝒮_M` (`memSM_positionPartial`);
- `MemSM.maxwellianProjection_fst` and `MemSM.sub_maxwellianProjection_fst`: `q = Π h` and
  `r = (I − Π) h` are in `𝒮_M`.

This is infrastructure, not a graph node.
-/

public section

open MeasureTheory Filter
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- **`Π f` is periodic** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex`; `Π` from l.1082–1094): if `f(x, y)` is `ℤⁿ`-periodic in the
position, then `Π f(x) = ∫ f(x, y) M(y) dy` is `ℤⁿ`-periodic. -/
theorem IsPeriodicInPosition.isPeriodic_maxwellianProjection {f : Vec n × Vec n → ℝ}
    (hf : IsPeriodicInPosition f) : IsPeriodic (maxwellianProjection f) := fun z x => by
  simp only [maxwellianProjection, hf z x]

/-- **The derivative of `Π h`** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex` that `x`-differentiations on `𝒮_M` are classical; `Π` from
l.1082–1094, `𝒮_M` from `def:SM`, l.1590–1597): for `h ∈ 𝒮_M`, the position derivative passes
under the Gaussian velocity integral, `D Π h(x) = ∫ M(y) Dₓ h(x, y) dy`. -/
theorem MemSM.hasFDerivAt_maxwellianProjection {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (x : Vec n) :
    HasFDerivAt (maxwellianProjection h)
      (∫ y, maxwellian y • fderiv ℝ (fun x' => h (x', y)) x) x := by
  have h1 := hasFDerivAt_integral_mul_maxwellian (hh.1.of_le (by simp))
    (fun k _ => hh.exists_iteratedFDeriv_le k) (g := fun _ => (1 : ℝ)) continuous_const
    ⟨1, 0, fun _ => by simp⟩ x
  simp only [one_mul] at h1
  exact h1

/-- The integrand `M(y) Dₓ h(x, y)` of `D Π h(x)` is integrable in `y`. -/
private theorem integrable_maxwellian_smul_fderiv_fiber {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (x : Vec n) :
    Integrable fun y => maxwellian y • fderiv ℝ (fun x' => h (x', y)) x := by
  obtain ⟨G, hG, hhG⟩ := hh.exists_iteratedFDeriv_le 1
  have hd : Differentiable ℝ h := hh.1.differentiable (by simp)
  have hpart : ∀ y, fderiv ℝ (fun x' => h (x', y)) x =
      (fderiv ℝ h (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)) := fun y =>
    ((hd (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).fderiv
  have hcont : Continuous fun y => fderiv ℝ (fun x' => h (x', y)) x := by
    simp only [hpart]
    exact ((hh.1.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  refine (hG 0).mono' (contDiff_maxwellian.continuous.smul hcont).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hle : ‖fderiv ℝ (fun x' => h (x', y)) x‖ ≤ G y := by
    rw [hpart]
    calc _ ≤ ‖fderiv ℝ h (x, y)‖ * ‖ContinuousLinearMap.inl ℝ (Vec n) (Vec n)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ h (x, y)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_inl_le_one ℝ _ _
      _ = ‖iteratedFDeriv ℝ 1 h (x, y)‖ := by rw [mul_one, norm_iteratedFDeriv_one]
      _ ≤ G y := hhG x y
  rw [norm_smul, Real.norm_of_nonneg (maxwellian_pos y).le, pow_zero, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hle (maxwellian_pos y).le

/-- **`∂_{x_k} Π h = Π ∂_{x_k} h`** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex` that `x`-differentiations on `𝒮_M` are classical; `Π` from
l.1082–1094, `𝒮_M` from `def:SM`, l.1590–1597). -/
theorem MemSM.fderiv_maxwellianProjection_apply {h : Vec n × Vec n → ℝ} (hh : MemSM h)
    (k : Fin n) (x : Vec n) :
    fderiv ℝ (maxwellianProjection h) x (EuclideanSpace.single k 1) =
      maxwellianProjection (positionPartial k h) x := by
  rw [(hh.hasFDerivAt_maxwellianProjection x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_maxwellian_smul_fderiv_fiber hh x)]
  simp only [smul_apply, smul_eq_mul, maxwellianProjection, positionPartial]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

/-- `Π h` is `Cᵐ` for every natural `m`, uniformly over `h ∈ 𝒮_M`. -/
private theorem contDiff_nat_maxwellianProjection (m : ℕ) :
    ∀ {h : Vec n × Vec n → ℝ}, MemSM h → ContDiff ℝ m (maxwellianProjection h) := by
  induction m with
  | zero =>
    intro h hh
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun x =>
      (hh.hasFDerivAt_maxwellianProjection x).differentiableAt
  | succ m ih =>
    intro h hh
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hh.hasFDerivAt_maxwellianProjection x).differentiableAt,
      fun hm => absurd hm (by simp), fun v => ?_⟩
    have hv : ∀ x, fderiv ℝ (maxwellianProjection h) x v =
        ∑ k, v k * maxwellianProjection (positionPartial k h) x := fun x => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      simp [map_sum, map_smul, hh.fderiv_maxwellianProjection_apply]
    simp only [hv]
    exact ContDiff.sum fun k _ => contDiff_const.mul (ih (memSM_positionPartial hh k))

/-- **`Π h` is smooth** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex` that `x`-differentiations on `𝒮_M` are classical, for `q = Π h` of
`eq:flux-defect`, l.2117–2125; `Π` from l.1082–1094, `𝒮_M` from `def:SM`, l.1590–1597). -/
theorem MemSM.contDiff_maxwellianProjection {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    ContDiff ℝ ∞ (maxwellianProjection h) :=
  contDiff_infty.2 fun m => contDiff_nat_maxwellianProjection m hh

/-- **`q = Π h` is in `𝒮_M`** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex`, for `q = Π h` of `eq:flux-defect`, l.2117–2125, regarded as a
function independent of `y` as in l.1088; `𝒮_M` from `def:SM`, l.1590–1597). -/
theorem MemSM.maxwellianProjection_fst {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    MemSM (fun p => maxwellianProjection h p.1) :=
  memSM_fun_fst hh.contDiff_maxwellianProjection hh.2.1.isPeriodic_maxwellianProjection

/-- **`r = (I − Π) h` is in `𝒮_M`** (infrastructure for the claim of l.2135–2136 of
`main-ndim-projection.tex`, for `r = (I − Π) h` of `eq:flux-defect`, l.2117–2125; `𝒮_M` from
`def:SM`, l.1590–1597). -/
theorem MemSM.sub_maxwellianProjection_fst {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    MemSM (fun p => h p - maxwellianProjection h p.1) :=
  hh.sub hh.maxwellianProjection_fst

end StationaryKFP
