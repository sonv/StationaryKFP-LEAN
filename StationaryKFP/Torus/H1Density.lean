/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
public import StationaryKFP.Torus.Lattice
import StationaryKFP.Torus.FourierParseval
import StationaryKFP.Torus.FourierWeakGradient
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.L2NormIntegral
import StationaryKFP.Torus.SobolevBridges
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The density of smooth periodic functions in `H¹(𝕋ⁿ)`

Infrastructure, no graph node (source `main-ndim-projection.tex` at commit `1f1676f`). The main
result comes first:
* `IsPeriodicH1With.exists_tendsto_h1Norm_sub`: every `(w, Dw)` with `IsPeriodicH1With w Dw` is
  the `h1Norm` limit of smooth `ℤⁿ`-periodic functions with the same mean;
* `IsPeriodicH1With.tendsto_h1Norm_re_sum_box_sub`: the approximants may be taken to be the real
  parts of the box truncations of the Fourier series of `w`, with their classical gradients
  converging to `Dw`;
* `tendsto_torusL2Norm_re_sum_box_sub` and `exists_tendsto_torusL2Norm_sub_of_memLp`: the same
  approximants give the `L²` density of smooth periodic functions, in the concrete and in the
  existential form.

This is the approximation the source invokes at l.2068–2069 ("valid for `w ∈ H¹` by approximation"),
made a theorem, for ruling R6's route "smooth functions first, then one density lemma". The
gradients of the truncations are the truncations of `Dw`, by the coefficient identity of
`Torus/FourierWeakGradient`, and the box truncations converge in `L²` by `Torus/FourierParseval`.
Nothing uses a mollifier library or outside code.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Private helpers -/

/-- The derivative of a finite Fourier sum. -/
private theorem hasFDerivAt_sum_mul_torusFourier (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (x : Vec n) :
    HasFDerivAt (fun y => ∑ k ∈ s, c k * torusFourier k y)
      (∑ k ∈ s, c k • ((2 * Real.pi * Complex.I * torusFourier k x) •
        (Complex.ofRealCLM.comp (innerSL ℝ (latticeVec k))))) x :=
  HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_torusFourier k x).const_mul (c k)

/-- The gradient of the real part of a finite Fourier sum, coordinatewise. -/
private theorem gradient_re_sum_mul_torusFourier (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (x : Vec n) (i : Fin n) :
    (∇ (fun y => (∑ k ∈ s, c k * torusFourier k y).re) x) i =
      (∑ k ∈ s, (2 * Real.pi * Complex.I * (k i : ℂ) * c k) * torusFourier k x).re := by
  rw [gradient_apply]
  have h := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_sum_mul_torusFourier s c x)
  have e : (fun y => (∑ k ∈ s, c k * torusFourier k y).re) =
      Complex.reCLM ∘ fun y => ∑ k ∈ s, c k * torusFourier k y := by
    funext y
    simp
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply, innerSL_apply_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.inner_single_right]
  simp only [latticeVec, one_mul, RCLike.conj_to_real]
  push_cast
  ring

/-- A finite Fourier sum is continuous. -/
private theorem continuous_sum_mul_torusFourier (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) : Continuous fun x => ∑ k ∈ s, c k * torusFourier k x :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (contDiff_torusFourier k).continuous

/-- The real part of a finite Fourier sum is smooth. -/
private theorem contDiff_re_sum_mul_torusFourier (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) : ContDiff ℝ ∞ fun x => (∑ k ∈ s, c k * torusFourier k x).re := by
  have h : ContDiff ℝ ∞ fun x => ∑ k ∈ s, c k * torusFourier k x :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_torusFourier k)
  exact Complex.reCLM.contDiff.comp h

/-- The real part of a finite Fourier sum is periodic. -/
private theorem isPeriodic_re_sum_mul_torusFourier (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) : IsPeriodic fun x => (∑ k ∈ s, c k * torusFourier k x).re := by
  intro z x
  simp only [isPeriodic_torusFourier _ z x]

/-- The mean of the real part of a finite Fourier sum over a set containing `0`. -/
private theorem integral_re_sum_mul_torusFourier {s : Finset (Fin n → ℤ)} (hs : 0 ∈ s)
    (c : (Fin n → ℤ) → ℂ) :
    ∫ x, (∑ k ∈ s, c k * torusFourier k x).re ∂torusVolume = (c 0).re := by
  have hint : Integrable (fun x => ∑ k ∈ s, c k * torusFourier k x) torusVolume :=
    integrable_torusVolume_of_continuous (continuous_sum_mul_torusFourier s c)
  have h0 := torusFourierCoeff_sum_mul_torusFourier s c 0
  simp only [hs, ↓reduceIte] at h0
  have h1 : torusFourierCoeff (fun x => ∑ m ∈ s, c m * torusFourier m x) 0 =
      ∫ x, ∑ m ∈ s, c m * torusFourier m x ∂torusVolume := by
    show ∫ x, torusFourier (-0) x * _ ∂torusVolume = _
    simp only [neg_zero, torusFourier_zero, one_mul]
  have h2 := integral_re hint
  simp only [RCLike.re_to_complex] at h2
  rw [h2, ← h1, h0]

/-- `0` lies in every box. -/
private theorem zero_mem_box (N : ℕ) : (0 : Fin n → ℤ) ∈ box N := by
  simp only [box, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc]
  intro _
  exact ⟨by simp, by simp⟩

/-- `‖V‖ ≤ Σᵢ |Vᵢ|` in `ℝⁿ`. -/
private theorem norm_le_sum_abs_apply (V : Vec n) : ‖V‖ ≤ ∑ i, |V i| := by
  have hV : V = ∑ i, EuclideanSpace.single i (V i) := by
    ext j
    simp
  calc ‖V‖ = ‖∑ i, EuclideanSpace.single i (V i)‖ := by rw [← hV]
    _ ≤ ∑ i, ‖EuclideanSpace.single i (V i)‖ := norm_sum_le _ _
    _ = ∑ i, |V i| := by simp

/-- `L²` convergence of the box truncations in the `torusL2Norm` form. -/
private theorem tendsto_torusL2Norm_sub_sum_box {f : Vec n → ℂ} (hf : MemLp f 2 torusVolume) :
    Tendsto (fun N : ℕ => torusL2Norm
      (fun x => f x - ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x)) atTop (𝓝 0) := by
  have hmem : ∀ N : ℕ, MemLp (fun x => f x - ∑ k ∈ box N, torusFourierCoeff f k *
      torusFourier k x) 2 torusVolume := fun N =>
    hf.sub (memLp_torus_of_continuous (continuous_sum_mul_torusFourier _ _))
  have he : ∀ N : ℕ, torusL2Norm (fun x => f x - ∑ k ∈ box N, torusFourierCoeff f k *
      torusFourier k x) = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x - ∑ k ∈ box N,
        torusFourierCoeff f k * torusFourier k x‖ ^ 2 ∂torusVolume)) := by
    intro N
    show eLpNorm _ 2 torusVolume = _
    rw [← eLpNorm_norm _ (hmem N).aestronglyMeasurable]
    exact eLpNorm_two_eq_ofReal_sqrt_integral_sq (hmem N).norm
  simp_rw [he]
  have h := (tendsto_integral_norm_sub_sum_box_sq hf).sqrt
  rw [Real.sqrt_zero] at h
  simpa using ENNReal.tendsto_ofReal h

/-- `h1Norm` tends to `0` when both components do. -/
private theorem tendsto_h1Norm_of_tendsto_torusL2Norm {f : ℕ → Vec n → ℝ}
    {F : ℕ → Vec n → Vec n} (hf : Tendsto (fun N => torusL2Norm (f N)) atTop (𝓝 0))
    (hF : Tendsto (fun N => torusL2Norm (F N)) atTop (𝓝 0)) :
    Tendsto (fun N => h1Norm (f N) (F N)) atTop (𝓝 0) := by
  have h1 := ((ENNReal.continuous_pow 2).tendsto 0).comp hf
  have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp hF
  have h3 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto _).comp (h1.add h2)
  have h0 : ((0 : ℝ≥0∞) ^ 2 + 0 ^ 2) ^ (1 / 2 : ℝ) = 0 := by
    rw [zero_pow two_ne_zero, add_zero]
    exact ENNReal.zero_rpow_of_pos (by norm_num)
  rw [h0] at h3
  exact h3

/-- The real parts of the box truncations of a real function keep its mean. -/
private theorem integral_re_sum_box (f : Vec n → ℝ) (N : ℕ) :
    ∫ x, (∑ k ∈ box N, torusFourierCoeff (fun y => (f y : ℂ)) k * torusFourier k x).re
      ∂torusVolume = ∫ x, f x ∂torusVolume := by
  rw [integral_re_sum_mul_torusFourier (zero_mem_box N)]
  show (∫ x, torusFourier (-0) x * (f x : ℂ) ∂torusVolume).re = _
  simp only [neg_zero, torusFourier_zero, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-! ### The targets -/

/-- **The box truncations converge in `L²`** (infrastructure, no graph node): for a real
`f ∈ L²(𝕋ⁿ)`, the real parts `Re Σ_{k ∈ box N} f̂(k) e_k` of the box truncations of its Fourier
series converge to `f` in `L²(𝕋ⁿ)`. It is stated for these concrete approximants, as the
`H¹` form below is; no gradient and no periodicity of `f` are needed (only its values on
the cell enter). Route: the convergence `tendsto_integral_norm_sub_sum_box_sq` of
`Torus/FourierParseval` (for `f` viewed in `ℂ`) and `|Re z − t| ≤ |z − t|` for real
`t`. -/
theorem tendsto_torusL2Norm_re_sum_box_sub {f : Vec n → ℝ} (hf : MemLp f 2 torusVolume) :
    Tendsto (fun N : ℕ => torusL2Norm (fun x => (∑ k ∈ box N,
      torusFourierCoeff (fun y => (f y : ℂ)) k * torusFourier k x).re - f x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_torusL2Norm_sub_sum_box hf.ofReal) (fun _ => zero_le) fun N => ?_
  refine eLpNorm_mono (((Complex.continuous_re.comp
    (continuous_sum_mul_torusFourier _ _)).aestronglyMeasurable).sub
      hf.aestronglyMeasurable) fun x => ?_
  rw [norm_sub_rev (E := ℂ)]
  calc ‖(∑ k ∈ box N, torusFourierCoeff (fun y => (f y : ℂ)) k * torusFourier k x).re - f x‖
      = |((∑ k ∈ box N, torusFourierCoeff (fun y => (f y : ℂ)) k * torusFourier k x)
          - (f x : ℂ)).re| := by simp [Real.norm_eq_abs]
    _ ≤ _ := Complex.abs_re_le_norm _

/-- **The box truncations converge in `H¹`** (infrastructure, no graph node): for an `H¹` pair
`(w, Dw)`, the real parts `v_N = Re Σ_{k ∈ box N} ŵ(k) e_k` of the box truncations of the
Fourier series of `w` converge to `w` in `h1Norm`, with their classical gradients converging to
`Dw`. It is stated for these concrete approximants. Route:
`∂ᵢ v_N = Re Σ_{k ∈ box N} 2πi kᵢ ŵ(k) e_k = Re S_N(Dᵢw)` (`hasFDerivAt_torusFourier` of
`Torus/FourierBasic`, and `Torus/FourierWeakGradient`), `|Re z − t| ≤ |z − t|` for real `t`, so
`‖v_N − w‖²_{L²} ≤ ∫ |S_N w − w|²` and `‖∇v_N − Dw‖²_{L²} ≤ Σᵢ ∫ |S_N(Dᵢw) − Dᵢw|²`, which tend to
`0` by `Torus/FourierParseval` (`w, Dᵢw ∈ L²`). -/
theorem IsPeriodicH1With.tendsto_h1Norm_re_sum_box_sub {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) :
    Tendsto (fun N : ℕ =>
      h1Norm (fun x => (∑ k ∈ box N, torusFourierCoeff (fun y => (w y : ℂ)) k *
          torusFourier k x).re - w x)
        (fun x => ∇ (fun y => (∑ k ∈ box N, torusFourierCoeff (fun y => (w y : ℂ)) k *
          torusFourier k y).re) x - Dw x)) atTop (𝓝 0) := by
  have hWL : MemLp (fun y => (w y : ℂ)) 2 torusVolume := hw.2.2.1.ofReal
  have hWiL : ∀ i, MemLp (fun y => (Dw y i : ℂ)) 2 torusVolume := fun i =>
    (hw.2.2.2.1.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).ofReal
  refine tendsto_h1Norm_of_tendsto_torusL2Norm ?_ ?_
  · -- the function
    exact tendsto_torusL2Norm_re_sum_box_sub hw.2.2.1
  · -- the gradient
    have hT := fun i => tendsto_torusL2Norm_sub_sum_box (hWiL i)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hT i
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun N => ?_
    have hmeas : ∀ i, AEStronglyMeasurable (fun x => (Dw x i : ℂ) - ∑ k ∈ box N,
        torusFourierCoeff (fun y => (Dw y i : ℂ)) k * torusFourier k x) torusVolume :=
      fun i => (hWiL i).aestronglyMeasurable.sub
        (continuous_sum_mul_torusFourier _ _).aestronglyMeasurable
    calc torusL2Norm (fun x => ∇ (fun y => (∑ k ∈ box N, torusFourierCoeff
          (fun y => (w y : ℂ)) k * torusFourier k y).re) x - Dw x)
        ≤ eLpNorm (∑ i, fun x => ‖(Dw x i : ℂ) - ∑ k ∈ box N,
            torusFourierCoeff (fun y => (Dw y i : ℂ)) k * torusFourier k x‖) 2 torusVolume := by
          refine eLpNorm_mono ((continuous_gradient (contDiff_re_sum_mul_torusFourier _ _
            |>.of_le (by simp))).aestronglyMeasurable.sub
            hw.2.2.2.1.aestronglyMeasurable) fun x => ?_
          refine (norm_le_sum_abs_apply _).trans ?_
          rw [Real.norm_eq_abs, Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg
            fun _ _ => norm_nonneg _)]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PiLp.sub_apply, gradient_re_sum_mul_torusFourier, norm_sub_rev (E := ℂ)]
          have e : ∀ k, 2 * Real.pi * Complex.I * (k i : ℂ) *
              torusFourierCoeff (fun y => (w y : ℂ)) k =
                torusFourierCoeff (fun y => (Dw y i : ℂ)) k := fun k =>
            (IsPeriodicH1With.torusFourierCoeff_weakGradient hw i k).symm
          simp only [e]
          calc |(∑ k ∈ box N, torusFourierCoeff (fun y => (Dw y i : ℂ)) k *
                torusFourier k x).re - Dw x i|
              = |((∑ k ∈ box N, torusFourierCoeff (fun y => (Dw y i : ℂ)) k *
                torusFourier k x) - (Dw x i : ℂ)).re| := by simp
            _ ≤ _ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, eLpNorm (fun x => ‖(Dw x i : ℂ) - ∑ k ∈ box N,
            torusFourierCoeff (fun y => (Dw y i : ℂ)) k * torusFourier k x‖) 2 torusVolume :=
          eLpNorm_sum_le one_le_two
      _ = ∑ i, torusL2Norm (fun x => (Dw x i : ℂ) - ∑ k ∈ box N,
            torusFourierCoeff (fun y => (Dw y i : ℂ)) k * torusFourier k x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          show _ = eLpNorm _ 2 torusVolume
          rw [eLpNorm_norm _ (hmeas i)]

/-- **The density lemma** (infrastructure, no graph node; the main result of this module): every
`(w, Dw)` with `IsPeriodicH1With w Dw` is the `h1Norm` limit of smooth `ℤⁿ`-periodic functions
with the same mean, their classical gradients converging to `Dw`. Route: the approximants of the
previous target; each is smooth and periodic (a finite sum of characters, then `Complex.re`), and
its mean is `Re ŵ(0) = ∫ w` because `0 ∈ box N` and `∫ e_k = [k = 0]`. -/
theorem IsPeriodicH1With.exists_tendsto_h1Norm_sub {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) :
    ∃ v : ℕ → Vec n → ℝ, (∀ N, ContDiff ℝ ∞ (v N)) ∧ (∀ N, IsPeriodic (v N)) ∧
      (∀ N, ∫ x, v N x ∂torusVolume = ∫ x, w x ∂torusVolume) ∧
      Tendsto (fun N => h1Norm (fun x => v N x - w x) (fun x => ∇ (v N) x - Dw x)) atTop
        (𝓝 0) :=
  ⟨fun N x => (∑ k ∈ box N, torusFourierCoeff (fun y => (w y : ℂ)) k * torusFourier k x).re,
    fun _ => contDiff_re_sum_mul_torusFourier _ _, fun _ => isPeriodic_re_sum_mul_torusFourier _ _,
    integral_re_sum_box w, IsPeriodicH1With.tendsto_h1Norm_re_sum_box_sub hw⟩

/-- **`L²` density of smooth periodic functions** (infrastructure, no graph node): every real
`f ∈ L²(𝕋ⁿ)` is the `L²` limit of smooth `ℤⁿ`-periodic functions with the same mean, the same
approximants `Re S_N f`; no gradient and no periodicity of `f` are needed (only its values on the
cell enter). Route: `tendsto_torusL2Norm_re_sum_box_sub`, and the mean as for the density
lemma. -/
theorem exists_tendsto_torusL2Norm_sub_of_memLp {f : Vec n → ℝ} (hf : MemLp f 2 torusVolume) :
    ∃ v : ℕ → Vec n → ℝ, (∀ N, ContDiff ℝ ∞ (v N)) ∧ (∀ N, IsPeriodic (v N)) ∧
      (∀ N, ∫ x, v N x ∂torusVolume = ∫ x, f x ∂torusVolume) ∧
      Tendsto (fun N => torusL2Norm (fun x => v N x - f x)) atTop (𝓝 0) :=
  ⟨fun N x => (∑ k ∈ box N, torusFourierCoeff (fun y => (f y : ℂ)) k * torusFourier k x).re,
    fun _ => contDiff_re_sum_mul_torusFourier _ _, fun _ => isPeriodic_re_sum_mul_torusFourier _ _,
    integral_re_sum_box f, tendsto_torusL2Norm_re_sum_box_sub hf⟩

end StationaryKFP
