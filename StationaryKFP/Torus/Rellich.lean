/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
public import StationaryKFP.Torus.Lattice
import StationaryKFP.Torus.FourierParseval
import StationaryKFP.Torus.FourierWeakGradient
import StationaryKFP.Torus.WeakCompactness
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Rellich on the torus

The external input `ext:rellich-torus` (named at l.3959–3960 of
`main-ndim-projection.tex` at commit `1f1676f`, consumed at `#compactness`, l.3959–3966),
proved by Fourier tails:
* `IsPeriodicH1With.integral_norm_sub_sum_box_sq_le`: the uniform tail bound
  `∫ |w − S_N w|² ≤ ∫ |∇w|² / (4π² (N + 1)²)` for the box truncations of the Fourier series;
* `tendsto_torusL2Norm_sub_of_tendsto_integral_mul`: the compact-operator form, weak `L²`
  convergence with bounded gradient energy gives strong `L²` convergence;
* `exists_strictMono_isPeriodicH1With_strongLimit`: the sequential form, a sequence bounded in
  `H¹(𝕋ⁿ)` has a subsequence that converges weakly in `H¹` and strongly in `L²` to one `H¹` pair
  (the identification of the strong limit with the weak `H¹` limit, implicit at l.3959–3966).

Route: Parseval's identity (`Torus/FourierParseval`) and the `H¹` coefficient identity
(`Torus/FourierWeakGradient`) give the tail bound; the weak compactness of `Torus/WeakCompactness`
gives the subsequence and its weak limit; the convergence of each Fourier coefficient and the tail
bound upgrade weak to strong convergence, by an `ε/3` argument. No diagonal argument is used.

The route is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality
argument, the Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route
(Kato's inequality, the nodal lemma and the Hopf lemma), elliptic regularity, a mollifier library
or outside code. The solution `u_ε` enters only through `IsCorrectedStationaryDensity b ε u`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Private helpers -/

private theorem continuous_boxSum (N : ℕ) (f : Vec n → ℂ) :
    Continuous fun x => ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (contDiff_torusFourier k).continuous

private theorem hasSum_tail {f : Vec n → ℂ} (hf : MemLp f 2 torusVolume) (N : ℕ) :
    HasSum (fun k => if k ∈ box N then 0 else ‖torusFourierCoeff f k‖ ^ 2)
      (∫ x, ‖f x - ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x‖ ^ 2
        ∂torusVolume) := by
  have hS := continuous_boxSum N f
  have hg := hasSum_sq_norm_torusFourierCoeff (hf.sub (memLp_torus_of_continuous hS))
  convert hg using 1
  funext k
  have he : Continuous (torusFourier (-k)) := (contDiff_torusFourier (-k)).continuous
  have h1 : Integrable (fun x => torusFourier (-k) x * f x) torusVolume :=
    (memLp_torus_of_continuous he).integrable_mul hf
  have h2 : Integrable (fun x => torusFourier (-k) x *
      ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x) torusVolume :=
    (memLp_torus_of_continuous (he.mul hS)).integrable one_le_two
  have hc : torusFourierCoeff
      (f - fun x => ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x) k =
        torusFourierCoeff f k - if k ∈ box N then torusFourierCoeff f k else 0 := by
    rw [← torusFourierCoeff_sum_mul_torusFourier (box N) (torusFourierCoeff f) k]
    show ∫ x, torusFourier (-k) x * (f x - ∑ m ∈ box N, torusFourierCoeff f m *
        torusFourier m x) ∂torusVolume = (∫ x, torusFourier (-k) x * f x ∂torusVolume) -
      ∫ x, torusFourier (-k) x * ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x
        ∂torusVolume
    rw [← integral_sub h1 h2]
    simp only [mul_sub]
  rw [hc]
  split_ifs <;> simp

private theorem norm_latticeVec_sq (k : Fin n → ℤ) :
    ‖latticeVec k‖ ^ 2 = ∑ i, ((k i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [latticeVec]

private theorem hasSum_sq_weakGradient {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) :
    HasSum (fun k => (2 * Real.pi) ^ 2 * ‖latticeVec k‖ ^ 2 *
      ‖torusFourierCoeff (fun y => (w y : ℂ)) k‖ ^ 2) (∫ x, ‖Dw x‖ ^ 2 ∂torusVolume) := by
  have hWi : ∀ i, MemLp (fun y => Dw y i) 2 torusVolume := fun i =>
    hw.2.2.2.1.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSum (fun k => ‖torusFourierCoeff (fun y => (Dw y i : ℂ)) k‖ ^ 2)
        (∫ x, ‖(Dw x i : ℂ)‖ ^ 2 ∂torusVolume) := fun i _ =>
    hasSum_sq_norm_torusFourierCoeff (hWi i).ofReal
  have hsum := hasSum_sum hi
  have e1 : (fun k => ∑ i, ‖torusFourierCoeff (fun y => (Dw y i : ℂ)) k‖ ^ 2) =
      fun k => (2 * Real.pi) ^ 2 * ‖latticeVec k‖ ^ 2 *
        ‖torusFourierCoeff (fun y => (w y : ℂ)) k‖ ^ 2 := by
    funext k
    simp only [IsPeriodicH1With.torusFourierCoeff_weakGradient hw, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, Complex.norm_intCast, norm_latticeVec_sq,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((k i : ℝ)) ^ 2 = |(k i : ℝ)| ^ 2 from (sq_abs _).symm]
    ring
  have e2 : (∑ i, ∫ x, ‖(Dw x i : ℂ)‖ ^ 2 ∂torusVolume) = ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Complex.norm_real]
      rw [EuclideanSpace.norm_sq_eq]
    · intro i _
      have hci : MemLp (fun y => (Dw y i : ℂ)) 2 torusVolume := (hWi i).ofReal
      exact (memLp_two_iff_integrable_sq_norm hci.aestronglyMeasurable).1 hci
  rw [e1, e2] at hsum
  exact hsum

private theorem sq_le_norm_latticeVec_sq_of_not_mem_box {N : ℕ} {k : Fin n → ℤ} (hk : k ∉ box N) :
    ((N : ℝ) + 1) ^ 2 ≤ ‖latticeVec k‖ ^ 2 := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  have h1 : ((N : ℤ) + 1) ≤ |k i| := by
    rcases le_or_gt 0 (k i) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have h2 : ((N : ℝ) + 1) ≤ |(k i : ℝ)| := by exact_mod_cast h1
  have h3 : ((N : ℝ) + 1) ^ 2 ≤ ((k i : ℝ)) ^ 2 := by
    rw [← sq_abs (k i : ℝ)]
    exact pow_le_pow_left₀ (by positivity) h2 2
  rw [norm_latticeVec_sq]
  exact h3.trans (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem torusFourierCoeff_ofReal_eq {f : Vec n → ℝ} (hf : MemLp f 2 torusVolume)
    (k : Fin n → ℤ) :
    torusFourierCoeff (fun y => (f y : ℂ)) k =
      ((∫ x, f x * (torusFourier (-k) x).re ∂torusVolume : ℝ) : ℂ) +
        ((∫ x, f x * (torusFourier (-k) x).im ∂torusVolume : ℝ) : ℂ) * Complex.I := by
  have he : Continuous (torusFourier (-k)) := (contDiff_torusFourier (-k)).continuous
  have hint : Integrable (fun x => torusFourier (-k) x * (f x : ℂ)) torusVolume :=
    (memLp_torus_of_continuous he).integrable_mul hf.ofReal
  have hre := integral_re hint
  have him := integral_im hint
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hre him
  conv_lhs => rw [← Complex.re_add_im (torusFourierCoeff (fun y => (f y : ℂ)) k)]
  show ((∫ x, torusFourier (-k) x * (f x : ℂ) ∂torusVolume).re : ℂ) +
      ((∫ x, torusFourier (-k) x * (f x : ℂ) ∂torusVolume).im : ℂ) * Complex.I = _
  rw [← hre, ← him]
  simp only [mul_comm (f _)]

private theorem tendsto_torusFourierCoeff_of_weak {w : ℕ → Vec n → ℝ} {w₀ : Vec n → ℝ}
    (hw : ∀ j, MemLp (w j) 2 torusVolume) (hw₀ : MemLp w₀ 2 torusVolume)
    (hlim : ∀ g, MemLp g 2 torusVolume → Tendsto (fun j => ∫ x, w j x * g x ∂torusVolume)
      atTop (𝓝 (∫ x, w₀ x * g x ∂torusVolume))) (k : Fin n → ℤ) :
    Tendsto (fun j => torusFourierCoeff (fun y => (w j y : ℂ)) k) atTop
      (𝓝 (torusFourierCoeff (fun y => (w₀ y : ℂ)) k)) := by
  have he : Continuous (torusFourier (-k)) := (contDiff_torusFourier (-k)).continuous
  have hre : MemLp (fun x => (torusFourier (-k) x).re) 2 torusVolume :=
    memLp_torus_of_continuous (Complex.continuous_re.comp he)
  have him : MemLp (fun x => (torusFourier (-k) x).im) 2 torusVolume :=
    memLp_torus_of_continuous (Complex.continuous_im.comp he)
  simp only [fun j => torusFourierCoeff_ofReal_eq (hw j) k, torusFourierCoeff_ofReal_eq hw₀ k]
  exact ((Complex.continuous_ofReal.tendsto _).comp (hlim _ hre)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hlim _ him)).mul_const _)

private theorem eLpNorm_eq_ofReal_sqrt {f : Vec n → ℂ} (hf : MemLp f 2 torusVolume) :
    eLpNorm f 2 torusVolume = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂torusVolume)) := by
  rw [← eLpNorm_norm _ hf.aestronglyMeasurable]
  exact eLpNorm_two_eq_ofReal_sqrt_integral_sq hf.norm

private theorem eLpNorm_sum_mul_torusFourier_le (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    eLpNorm (fun x => ∑ k ∈ s, c k * torusFourier k x) 2 torusVolume ≤
      ENNReal.ofReal (∑ k ∈ s, ‖c k‖) := by
  have hcont : Continuous fun x => ∑ k ∈ s, c k * torusFourier k x :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (contDiff_torusFourier k).continuous
  have hb : ∀ x, ‖∑ k ∈ s, c k * torusFourier k x‖ ≤ ∑ k ∈ s, ‖c k‖ := fun x => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_torusFourier, mul_one]
  have h := eLpNorm_le_of_ae_bound (p := 2) hcont.aestronglyMeasurable (ae_of_all torusVolume hb)
  have h1 : (torusVolume : Measure (Vec n)) univ = 1 := by
    rw [Measure.restrict_apply_univ, volume_unitCube]
  rw [h1, ENNReal.one_rpow, one_mul] at h
  exact h

private noncomputable def boxSum (N : ℕ) (f : Vec n → ℂ) (x : Vec n) : ℂ :=
  ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x

/-! ### The targets -/

/-- **The uniform Fourier tail bound** (infrastructure for `ext:rellich-torus`): for
`(w, Dw) ∈ H¹(𝕋ⁿ)` and every `N`, the box truncation `S_N w = Σ_{k ∈ box N} ŵ(k) e_k` satisfies
`∫ |w − S_N w|² ≤ ∫ |∇w|² / (4π² (N + 1)²)`. Route: the tail identity
`∫ |w − S_N w|² = Σ_{k ∉ box N} |ŵ(k)|²` (Parseval, `hasSum_sq_norm_torusFourierCoeff`, for
`w − S_N w`, with `torusFourierCoeff_sum_mul_torusFourier`), the gradient Parseval identity
`Σ_k 4π² |k|² |ŵ(k)|² = ∫ |∇w|²` (`IsPeriodicH1With.torusFourierCoeff_weakGradient`, summed over the
coordinates), and `|k| ≥ N + 1` off `box N`. -/
theorem IsPeriodicH1With.integral_norm_sub_sum_box_sq_le {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) (N : ℕ) :
    ∫ x, ‖(w x : ℂ) - ∑ k ∈ box N, torusFourierCoeff (fun y => (w y : ℂ)) k *
        torusFourier k x‖ ^ 2 ∂torusVolume ≤
      (∫ x, ‖Dw x‖ ^ 2 ∂torusVolume) / ((2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2) := by
  have hT := hasSum_tail hw.2.2.1.ofReal N
  have hG := (hasSum_sq_weakGradient hw).div_const ((2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2)
  refine hasSum_le (fun k => ?_) hT hG
  have hpos : 0 < (2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2 := by positivity
  split_ifs with hk
  · positivity
  · rw [le_div_iff₀ hpos]
    have hk' := sq_le_norm_latticeVec_sq_of_not_mem_box hk
    have hc : 0 ≤ ‖torusFourierCoeff (fun y => (w y : ℂ)) k‖ ^ 2 := sq_nonneg _
    have h2π : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
    calc ‖torusFourierCoeff (fun y => (w y : ℂ)) k‖ ^ 2 * ((2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2)
        ≤ ‖torusFourierCoeff (fun y => (w y : ℂ)) k‖ ^ 2 *
            ((2 * Real.pi) ^ 2 * ‖latticeVec k‖ ^ 2) := by gcongr
      _ = (2 * Real.pi) ^ 2 * ‖latticeVec k‖ ^ 2 *
            ‖torusFourierCoeff (fun y => (w y : ℂ)) k‖ ^ 2 := by ring

/-- **Rellich, the compact-operator form** (`ext:rellich-torus`: the embedding
`H¹(𝕋ⁿ) ↪ L²(𝕋ⁿ)` is compact, as a map from weakly to strongly convergent sequences): if `H¹`
pairs `(w_j, Dw_j)` have bounded gradient energy `∫ |Dw_j|² ≤ C` and `w_j ⇀ w₀` weakly in
`L²(𝕋ⁿ)`, then `w_j → w₀` strongly in `L²(𝕋ⁿ)`. Route: the three-term splitting
`‖w_j − w₀‖ ≤ ‖w_j − S_N w_j‖ + ‖S_N (w_j − w₀)‖ + ‖S_N w₀ − w₀‖`: the first term is uniformly
small by the tail bound, the third by `tendsto_integral_norm_sub_sum_box_sq`, and the
second is a finite Fourier sum whose coefficients converge (test the weak limit against the real
and imaginary parts of `e_{−k}`); an `ε/3` argument in `ℝ≥0∞`. -/
theorem tendsto_torusL2Norm_sub_of_tendsto_integral_mul {w : ℕ → Vec n → ℝ}
    {Dw : ℕ → Vec n → Vec n} (hw : ∀ j, IsPeriodicH1With (w j) (Dw j)) {C : ℝ}
    (hC : ∀ j, ∫ x, ‖Dw j x‖ ^ 2 ∂torusVolume ≤ C) {w₀ : Vec n → ℝ}
    (hw₀ : MemLp w₀ 2 torusVolume)
    (hlim : ∀ g, MemLp g 2 torusVolume → Tendsto (fun j => ∫ x, w j x * g x ∂torusVolume)
      atTop (𝓝 (∫ x, w₀ x * g x ∂torusVolume))) :
    Tendsto (fun j => torusL2Norm (fun x => w j x - w₀ x)) atTop (𝓝 0) := by
  have hA : ∀ j, MemLp (fun y => (w j y : ℂ)) 2 torusVolume := fun j => (hw j).2.2.1.ofReal
  have hA₀ : MemLp (fun y => (w₀ y : ℂ)) 2 torusVolume := hw₀.ofReal
  have hSL : ∀ N f, MemLp (boxSum (n := n) N f) 2 torusVolume := fun N f =>
    memLp_torus_of_continuous (continuous_boxSum N f)
  -- the three-term splitting
  have hsplit : ∀ j N, torusL2Norm (fun x => w j x - w₀ x) ≤
      eLpNorm (fun x => (w j x : ℂ) - boxSum N (fun y => (w j y : ℂ)) x) 2 torusVolume +
        eLpNorm (fun x => ∑ k ∈ box N, (torusFourierCoeff (fun y => (w j y : ℂ)) k -
          torusFourierCoeff (fun y => (w₀ y : ℂ)) k) * torusFourier k x) 2 torusVolume +
        eLpNorm (fun x => boxSum N (fun y => (w₀ y : ℂ)) x - (w₀ x : ℂ)) 2 torusVolume := by
    intro j N
    have hmeas : AEStronglyMeasurable (fun x => w j x - w₀ x) torusVolume :=
      ((hw j).2.2.1.sub hw₀).aestronglyMeasurable
    have hpt : ∀ x, ‖w j x - w₀ x‖ ≤ ‖((w j x : ℂ) - boxSum N (fun y => (w j y : ℂ)) x) +
        (∑ k ∈ box N, (torusFourierCoeff (fun y => (w j y : ℂ)) k -
          torusFourierCoeff (fun y => (w₀ y : ℂ)) k) * torusFourier k x) +
        (boxSum N (fun y => (w₀ y : ℂ)) x - (w₀ x : ℂ))‖ := by
      intro x
      have hmid : (∑ k ∈ box N, (torusFourierCoeff (fun y => (w j y : ℂ)) k -
          torusFourierCoeff (fun y => (w₀ y : ℂ)) k) * torusFourier k x) =
            boxSum N (fun y => (w j y : ℂ)) x - boxSum N (fun y => (w₀ y : ℂ)) x := by
        simp only [boxSum, sub_mul, Finset.sum_sub_distrib]
      rw [hmid]
      have e : ((w j x : ℂ) - boxSum N (fun y => (w j y : ℂ)) x) +
          (boxSum N (fun y => (w j y : ℂ)) x - boxSum N (fun y => (w₀ y : ℂ)) x) +
          (boxSum N (fun y => (w₀ y : ℂ)) x - (w₀ x : ℂ)) = ((w j x - w₀ x : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real]
    refine (eLpNorm_mono hmeas hpt).trans ?_
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_left (eLpNorm_add_le one_le_two) _)
  -- term 1: uniform tail bound
  have hT1 : ∀ j N, eLpNorm (fun x => (w j x : ℂ) - boxSum N (fun y => (w j y : ℂ)) x) 2
      torusVolume ≤ ENNReal.ofReal (Real.sqrt (C / ((2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2))) := by
    intro j N
    have hm : MemLp (fun x => (w j x : ℂ) - boxSum N (fun y => (w j y : ℂ)) x) 2 torusVolume :=
      (hA j).sub (hSL N _)
    rw [eLpNorm_eq_ofReal_sqrt hm]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    refine (IsPeriodicH1With.integral_norm_sub_sum_box_sq_le (hw j) N).trans ?_
    gcongr
    exact hC j
  have hT1lim : Tendsto (fun N : ℕ => ENNReal.ofReal
      (Real.sqrt (C / ((2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    rw [← Real.sqrt_zero]
    refine (Real.continuous_sqrt.tendsto 0).comp ?_
    have h : Tendsto (fun N : ℕ => (2 * Real.pi) ^ 2 * ((N : ℝ) + 1) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      refine (tendsto_pow_atTop two_ne_zero).comp ?_
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := C)).div_atTop h
  -- term 3: the truncations of `w₀`
  have hT3 : Tendsto (fun N : ℕ => eLpNorm (fun x => boxSum N (fun y => (w₀ y : ℂ)) x -
      (w₀ x : ℂ)) 2 torusVolume) atTop (𝓝 0) := by
    have he : ∀ N : ℕ, eLpNorm (fun x => boxSum N (fun y => (w₀ y : ℂ)) x - (w₀ x : ℂ)) 2
        torusVolume = ENNReal.ofReal (Real.sqrt (∫ x, ‖(w₀ x : ℂ) - ∑ k ∈ box N,
          torusFourierCoeff (fun y => (w₀ y : ℂ)) k * torusFourier k x‖ ^ 2 ∂torusVolume)) := by
      intro N
      have hm : MemLp (fun x => boxSum N (fun y => (w₀ y : ℂ)) x - (w₀ x : ℂ)) 2 torusVolume :=
        (hSL N _).sub hA₀
      rw [eLpNorm_eq_ofReal_sqrt hm]
      congr 3
      funext x
      rw [norm_sub_rev]
      rfl
    simp_rw [he]
    have h := (tendsto_integral_norm_sub_sum_box_sq hA₀).sqrt
    rw [Real.sqrt_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  -- term 2: finitely many coefficients
  have hT2 : ∀ N : ℕ, Tendsto (fun j => eLpNorm (fun x => ∑ k ∈ box N,
      (torusFourierCoeff (fun y => (w j y : ℂ)) k - torusFourierCoeff (fun y => (w₀ y : ℂ)) k) *
        torusFourier k x) 2 torusVolume) atTop (𝓝 0) := by
    intro N
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun j => eLpNorm_sum_mul_torusFourier_le _ _
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h := tendsto_finsetSum (box N) fun k _ =>
      ((tendsto_torusFourierCoeff_of_weak (fun j => (hw j).2.2.1) hw₀ hlim k).sub_const
        (torusFourierCoeff (fun y => (w₀ y : ℂ)) k)).norm
    simpa using h
  -- the ε/3 argument
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨N, hN1, hN3⟩ := ((ENNReal.tendsto_nhds_zero.1 hT1lim _ hε3).and
    (ENNReal.tendsto_nhds_zero.1 hT3 _ hε3)).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hT2 N) _ hε3] with j hj
  calc torusL2Norm (fun x => w j x - w₀ x)
      ≤ _ := hsplit j N
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr; exact (hT1 j N).trans hN1
    _ = ε := ENNReal.add_thirds ε

/-- **Rellich on the torus, sequential form** (`ext:rellich-torus`, whose conclusion is "a
bounded sequence in `H¹` has a subsequence that converges strongly in `L²`", with "to the same
limit" from its use at `#compactness`, where the source tacitly identifies the strong `L²`
limit with the weak `H¹` limit; the form of `#compactness`, l.3959–3966): a sequence of `H¹` pairs
bounded in `h1Norm` has a subsequence that converges weakly in `H¹(𝕋ⁿ)` (both components weakly
in `L²`, as in `exists_strictMono_isPeriodicH1With_weakLimit`) and strongly in `L²(𝕋ⁿ)`
to the same `H¹` pair. Route: weak compactness (`Torus/WeakCompactness`), then the previous target
with `C = (h1Norm bound)²`. -/
theorem exists_strictMono_isPeriodicH1With_strongLimit {w : ℕ → Vec n → ℝ}
    {Dw : ℕ → Vec n → Vec n} (hw : ∀ j, IsPeriodicH1With (w j) (Dw j)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hb : ∀ j, h1Norm (w j) (Dw j) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w₀ : Vec n → ℝ, ∃ Dw₀ : Vec n → Vec n,
      IsPeriodicH1With w₀ Dw₀ ∧
      Tendsto (fun j => torusL2Norm (fun x => w (φ j) x - w₀ x)) atTop (𝓝 0) ∧
      (∀ g, MemLp g 2 torusVolume → Tendsto (fun j => ∫ x, w (φ j) x * g x ∂torusVolume)
        atTop (𝓝 (∫ x, w₀ x * g x ∂torusVolume))) ∧
      (∀ G, MemLp G 2 torusVolume → Tendsto (fun j => ∫ x, ⟪Dw (φ j) x, G x⟫ ∂torusVolume)
        atTop (𝓝 (∫ x, ⟪Dw₀ x, G x⟫ ∂torusVolume))) := by
  obtain ⟨φ, hφ, w₀, Dw₀, h₀, hl1, hl2⟩ := exists_strictMono_isPeriodicH1With_weakLimit hw hC hb
  refine ⟨φ, hφ, w₀, Dw₀, h₀, ?_, hl1, hl2⟩
  refine tendsto_torusL2Norm_sub_of_tendsto_integral_mul (fun j => hw (φ j))
    (C := C.toReal ^ 2)
    (fun j => ?_) h₀.2.2.1 hl1
  have h1 : torusL2Norm (Dw (φ j)) ≤ C := (torusL2Norm_le_h1Norm_right _ _).trans (hb _)
  have h2 := eLpNorm_two_eq_ofReal_sqrt_integral_sq (hw (φ j)).2.2.2.1.norm
  rw [eLpNorm_norm _ (hw (φ j)).2.2.2.1.aestronglyMeasurable] at h2
  have h3 : Real.sqrt (∫ x, ‖Dw (φ j) x‖ ^ 2 ∂torusVolume) ≤ C.toReal := by
    have := ENNReal.toReal_mono hC h1
    change (eLpNorm (Dw (φ j)) 2 torusVolume).toReal ≤ C.toReal at this
    rw [h2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
    exact this
  have h4 : 0 ≤ ∫ x, ‖Dw (φ j) x‖ ^ 2 ∂torusVolume :=
    integral_nonneg fun x => sq_nonneg _
  calc ∫ x, ‖Dw (φ j) x‖ ^ 2 ∂torusVolume
      = Real.sqrt (∫ x, ‖Dw (φ j) x‖ ^ 2 ∂torusVolume) ^ 2 := (Real.sq_sqrt h4).symm
    _ ≤ C.toReal ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

end StationaryKFP
