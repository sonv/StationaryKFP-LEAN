/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance

/-!
# The Poincaré–Wirtinger inequality on `𝕋ⁿ`

The Poincaré–Wirtinger inequality `‖f − f̄‖_{L²(𝕋ⁿ)} ≤ C_n ‖∇f‖_{L²(𝕋ⁿ)}`, `f̄ = ∫_{𝕋ⁿ} f`, of
`main-ndim-projection.tex` (commit `1f1676f`), l.1891–1892, for `C¹` functions `f` on `ℝⁿ`: graph
node `ext:poincare-torus`, in the form its use inside `eq:anchored-poincare` (l.1891–1893) needs,
since that lemma is applied only to the smooth `u_ε^{−p/2}`. The node's other use, at
l.3929–3930, is the `H¹` statement `IsPeriodicH1With.exists_ae_eq_const` of
`StationaryKFP.Torus.ZeroWeakGradient`; the inequality for general `H¹` functions is not proved
here. Both forms below are proved with the explicit constant `C = n 2ⁿ` for the squared
inequality:
* `exists_integral_sq_sub_integral_le`: `∫_{𝕋ⁿ} (f − f̄)² ≤ C ∫_{𝕋ⁿ} |∇f|²`;
* `exists_torusL2Norm_sub_integral_le`: `‖f − f̄‖_{L²(𝕋ⁿ)} ≤ √C ‖∇f‖_{L²(𝕋ⁿ)}`.

The source uses this external input of the graph without proof. The `H¹` forms,
`exists_integral_sq_sub_integral_le_h1` and `exists_torusL2Norm_sub_integral_le_h1`, are in
`StationaryKFP.Torus.PoincareH1`.

Periodicity is not needed: the inequality holds on the open unit cube `Q = (0,1)ⁿ`, which carries
`torusVolume`, for every `C¹` function on `ℝⁿ`. The proof is elementary and goes along straight
segments.
* For `x, y ∈ Q`, `f x − f y = ∫₀¹ ⟪∇f(y + t(x − y)), x − y⟫ dt`, so the Cauchy–Schwarz
  inequality and `|x − y|² ≤ n` give `(f x − f y)² ≤ n ∫₀¹ G(y + t(x − y)) dt`, where `G` is
  `|∇f|²` on `Q` and `0` outside: the segment stays in the convex set `Q`.
* For each `t`, `∫_Q ∫_Q G(y + t(x − y)) dy dx ≤ 2ⁿ ∫ G`: the homothety `x ↦ y + t(x − y)` (if
  `t ≥ 1/2`) or `y ↦ y + t(x − y)` (if `t ≤ 1/2`) has Jacobian at least `2⁻ⁿ`.
* `Q` has volume `1`, so `(f x − f̄)² = (∫_Q (f x − f y) dy)² ≤ ∫_Q (f x − f y)² dy`, and Tonelli's
  theorem gives `∫_Q (f − f̄)² ≤ n 2ⁿ ∫_Q |∇f|²`.

No Fourier analysis on the torus is used.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Segments in the unit cube -/

/-- The open unit cube is convex: the segment between two of its points stays inside. -/
private theorem add_smul_sub_mem_unitCube {x y : Vec n} (hx : x ∈ unitCube)
    (hy : y ∈ unitCube) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : y + t • (x - y) ∈ unitCube :=
  fun i => by simpa using (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (hy i) (hx i) ht

/-- Two points of the open unit cube are at squared distance at most `n`. -/
private theorem norm_sub_sq_le_of_mem_unitCube {x y : Vec n} (hx : x ∈ unitCube)
    (hy : y ∈ unitCube) : ‖x - y‖ ^ 2 ≤ n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, (x - y) i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have hxi := hx i
        have hyi := hy i
        rw [PiLp.sub_apply]
        nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]
    _ = n := by simp

/-! ### The Cauchy–Schwarz inequality for a probability measure -/

/-- `(∫ g)² ≤ ∫ g²` for a probability measure: the variance is nonnegative. -/
private theorem sq_integral_le_integral_sq_of_isProbabilityMeasure {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : MemLp g 2 μ) : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have h := ProbabilityTheory.variance_nonneg g μ
  rw [ProbabilityTheory.variance_eq_sub hg, sub_nonneg] at h
  exact h

/-- `(∫₀¹ h)² ≤ ∫₀¹ h²` for a continuous `h`. -/
private theorem sq_intervalIntegral_le {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ t in (0 : ℝ)..1, h t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, h t ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact sq_integral_le_integral_sq_of_isProbabilityMeasure
    ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).2 (hh.pow 2).integrableOn_Ioc)

/-! ### The fundamental theorem of calculus along a segment -/

/-- `(f x − f y)² ≤ |x − y|² ∫₀¹ |∇f(y + t(x − y))|² dt` for a `C¹` function `f`. -/
private theorem sq_sub_le_norm_sq_mul_integral {f : Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : Vec n) :
    (f x - f y) ^ 2 ≤ ‖x - y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖∇ f (y + t • (x - y))‖ ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgc : Continuous (∇ f) := continuous_gradient hf
  have hp : Continuous fun t : ℝ => y + t • (x - y) := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (y + s • (x - y)))
      ⟪∇ f (y + t • (x - y)), x - y⟫ t := by
    intro t
    have hseg : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) t := by
      simpa using HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id t) (x - y))
    rw [inner_gradient_left]
    exact (hfd _).hasFDerivAt.comp_hasDerivAt t hseg
  have hcont : Continuous fun t : ℝ => ⟪∇ f (y + t • (x - y)), x - y⟫ :=
    (hgc.comp hp).inner continuous_const
  have hFTC : ∫ t in (0 : ℝ)..1, ⟪∇ f (y + t • (x - y)), x - y⟫ = f x - f y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 1)]
    simp
  rw [← hFTC]
  calc (∫ t in (0 : ℝ)..1, ⟪∇ f (y + t • (x - y)), x - y⟫) ^ 2
      ≤ ∫ t in (0 : ℝ)..1, ⟪∇ f (y + t • (x - y)), x - y⟫ ^ 2 := sq_intervalIntegral_le hcont
    _ ≤ ∫ t in (0 : ℝ)..1, ‖x - y‖ ^ 2 * ‖∇ f (y + t • (x - y))‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hcont.pow 2).intervalIntegrable 0 1)
          ((continuous_const.mul ((hgc.comp hp).norm.pow 2)).intervalIntegrable 0 1)
          fun t _ => ?_
        rw [← sq_abs, ← mul_pow, mul_comm ‖x - y‖]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖x - y‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖∇ f (y + t • (x - y))‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _

/-! ### Lebesgue measure under a homothety -/

/-- `∫ G(s x + c) dx = s⁻ⁿ ∫ G` for `s > 0`. -/
private theorem lintegral_comp_smul_add {G : Vec n → ℝ≥0∞} (hG : Measurable G) {s : ℝ}
    (hs : 0 < s) (c : Vec n) :
    ∫⁻ x, G (s • x + c) = ENNReal.ofReal ((s ^ n)⁻¹) * ∫⁻ x, G x := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (Vec n)) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hs n))] at hmap
  calc ∫⁻ x, G (s • x + c) = ∫⁻ x, G (x + c) ∂Measure.map (fun x => s • x) volume :=
        (lintegral_map (hG.comp (measurable_add_const c)) (measurable_const_smul s)).symm
    _ = ENNReal.ofReal ((s ^ n)⁻¹) * ∫⁻ x, G x := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_add_right_eq_self G c]

/-- `s⁻ⁿ ≤ 2ⁿ` for `s ≥ 1/2`. -/
private theorem ofReal_inv_pow_le {s : ℝ} (hs : 1 / 2 ≤ s) :
    ENNReal.ofReal ((s ^ n)⁻¹) ≤ 2 ^ n := by
  have hs0 : 0 < s := by linarith
  calc ENNReal.ofReal ((s ^ n)⁻¹) ≤ ENNReal.ofReal (2 ^ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.2 hs0.le)
          (inv_le_of_inv_le₀ two_pos (by linarith)) n
    _ = 2 ^ n := by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-! ### Integrating along all segments in the cube -/

/-- For each real `t`, `∫_Q ∫_Q G(y + t(x − y)) dy dx ≤ 2ⁿ ∫ G`: integrate first in `x` if
`t ≥ 1/2` and first in `y` if `t ≤ 1/2`, with the Jacobian `|t|ⁿ` or `|1 − t|ⁿ`, at least `2⁻ⁿ`. -/
private theorem lintegral_lintegral_segment_le {G : Vec n → ℝ≥0∞} (hG : Measurable G) (t : ℝ) :
    ∫⁻ x in unitCube, ∫⁻ y in unitCube, G (y + t • (x - y)) ≤ 2 ^ n * ∫⁻ z, G z := by
  have hQ : volume (unitCube : Set (Vec n)) = 1 := volume_unitCube
  rcases le_total (1 / 2) t with h | h
  · -- Integrate first in `x`.
    have hmeas : AEMeasurable (Function.uncurry fun x y : Vec n => G (y + t • (x - y)))
        ((volume.restrict unitCube).prod (volume.restrict unitCube)) :=
      (hG.comp (by fun_prop)).aemeasurable
    rw [lintegral_lintegral_swap hmeas]
    calc ∫⁻ y in unitCube, ∫⁻ x in unitCube, G (y + t • (x - y))
        ≤ ∫⁻ _y in unitCube, ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ z, G z := by
          refine lintegral_mono fun y => (setLIntegral_le_lintegral _ _).trans_eq ?_
          rw [← lintegral_comp_smul_add hG (by linarith) ((1 - t) • y)]
          refine lintegral_congr fun x => ?_
          congr 1
          rw [smul_sub, sub_smul, one_smul]
          abel
      _ = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ z, G z := by rw [setLIntegral_const, hQ, mul_one]
      _ ≤ 2 ^ n * ∫⁻ z, G z := by gcongr; exact ofReal_inv_pow_le h
  · -- Integrate first in `y`.
    calc ∫⁻ x in unitCube, ∫⁻ y in unitCube, G (y + t • (x - y))
        ≤ ∫⁻ _x in unitCube, ENNReal.ofReal (((1 - t) ^ n)⁻¹) * ∫⁻ z, G z := by
          refine lintegral_mono fun x => (setLIntegral_le_lintegral _ _).trans_eq ?_
          rw [← lintegral_comp_smul_add hG (by linarith) (t • x)]
          refine lintegral_congr fun y => ?_
          congr 1
          rw [smul_sub, sub_smul, one_smul]
          abel
      _ = ENNReal.ofReal (((1 - t) ^ n)⁻¹) * ∫⁻ z, G z := by
          rw [setLIntegral_const, hQ, mul_one]
      _ ≤ 2 ^ n * ∫⁻ z, G z := by gcongr; exact ofReal_inv_pow_le (by linarith)

/-- `∫_Q ∫_Q ∫₀¹ G(y + t(x − y)) dt dy dx ≤ 2ⁿ ∫ G`, by Tonelli's theorem and
`lintegral_lintegral_segment_le`. -/
private theorem lintegral_lintegral_lintegral_segment_le {G : Vec n → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x in unitCube, ∫⁻ y in unitCube, ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) ≤
      2 ^ n * ∫⁻ z, G z := by
  have hF : Measurable fun q : (Vec n × ℝ) × Vec n => G (q.2 + q.1.2 • (q.1.1 - q.2)) :=
    hG.comp (by fun_prop)
  have hswap1 : ∀ x : Vec n, ∫⁻ y in unitCube, ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in unitCube, G (y + t • (x - y)) := fun x =>
    lintegral_lintegral_swap (hG.comp (by fun_prop)).aemeasurable
  have hswap2 : ∫⁻ x in unitCube, ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in unitCube,
        G (y + t • (x - y)) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in unitCube, ∫⁻ y in unitCube, G (y + t • (x - y)) :=
    lintegral_lintegral_swap
      (Measurable.lintegral_prod_right' (ν := volume.restrict unitCube) hF).aemeasurable
  rw [lintegral_congr hswap1, hswap2]
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in unitCube, ∫⁻ y in unitCube, G (y + t • (x - y))
      ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, 2 ^ n * ∫⁻ z, G z :=
        setLIntegral_mono' measurableSet_Ioc fun t _ => lintegral_lintegral_segment_le hG t
    _ = 2 ^ n * ∫⁻ z, G z := by rw [setLIntegral_const, Real.volume_Ioc]; simp

/-! ### The Poincaré–Wirtinger inequality, as a Lebesgue integral -/

/-- `∫_Q (f − f̄)² ≤ n 2ⁿ ∫_Q |∇f|²` for a `C¹` function `f`, with Lebesgue integrals. -/
private theorem lintegral_sq_sub_integral_le {f : Vec n → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ x, ENNReal.ofReal ((f x - ∫ y, f y ∂torusVolume) ^ 2) ∂torusVolume ≤
      ENNReal.ofReal (n * 2 ^ n) * ∫⁻ x, ENNReal.ofReal (‖∇ f x‖ ^ 2) ∂torusVolume := by
  have : IsProbabilityMeasure (torusVolume : Measure (Vec n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  set G : Vec n → ℝ≥0∞ := unitCube.indicator fun z => ENNReal.ofReal (‖∇ f z‖ ^ 2) with hG_def
  have hGm : Measurable G :=
    (ENNReal.measurable_ofReal.comp ((continuous_gradient hf).norm.pow 2).measurable).indicator
      measurableSet_unitCube
  have hfc : Continuous f := hf.continuous
  have hfi : Integrable f torusVolume := (memLp_torus_of_continuous hfc).integrable one_le_two
  -- The Cauchy–Schwarz inequality in `y`.
  have hJ : ∀ x, ENNReal.ofReal ((f x - ∫ y, f y ∂torusVolume) ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂torusVolume := by
    intro x
    have hL2 : MemLp (fun y => f x - f y) 2 torusVolume :=
      memLp_torus_of_continuous (continuous_const.sub hfc)
    have hmean : ∫ y, (f x - f y) ∂torusVolume = f x - ∫ y, f y ∂torusVolume := by
      rw [integral_sub (integrable_const _) hfi, integral_const, probReal_univ, one_smul]
    rw [← ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _), ← hmean]
    exact ENNReal.ofReal_le_ofReal (sq_integral_le_integral_sq_of_isProbabilityMeasure hL2)
  -- The bound along each segment.
  have hseg : ∀ x ∈ unitCube, ∀ y ∈ unitCube, ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ENNReal.ofReal n * ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) := by
    intro x hx y hy
    have hcont : Continuous fun t : ℝ => ‖∇ f (y + t • (x - y))‖ ^ 2 :=
      ((continuous_gradient hf).comp (by fun_prop)).norm.pow 2
    have hI : 0 ≤ ∫ t in (0 : ℝ)..1, ‖∇ f (y + t • (x - y))‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h1 : (f x - f y) ^ 2 ≤ n * ∫ t in (0 : ℝ)..1, ‖∇ f (y + t • (x - y))‖ ^ 2 :=
      (sq_sub_le_norm_sq_mul_integral hf x y).trans
        (mul_le_mul_of_nonneg_right (norm_sub_sq_le_of_mem_unitCube hx hy) hI)
    have h2 : ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖∇ f (y + t • (x - y))‖ ^ 2) =
        ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
          (ae_of_all _ fun _ => sq_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hG_def, indicator_of_mem (add_smul_sub_mem_unitCube hx hy (Ioc_subset_Icc_self ht))]
    rw [← h2, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal h1
  calc ∫⁻ x, ENNReal.ofReal ((f x - ∫ y, f y ∂torusVolume) ^ 2) ∂torusVolume
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂torusVolume ∂torusVolume :=
        lintegral_mono hJ
    _ ≤ ∫⁻ x in unitCube, ∫⁻ y in unitCube,
          ENNReal.ofReal n * ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) :=
        setLIntegral_mono' measurableSet_unitCube fun x hx =>
          setLIntegral_mono' measurableSet_unitCube fun y hy => hseg x hx y hy
    _ = ∫⁻ x in unitCube, ENNReal.ofReal n * ∫⁻ y in unitCube,
          ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) :=
        lintegral_congr fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal n * ∫⁻ x in unitCube, ∫⁻ y in unitCube,
          ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (x - y)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal n * (2 ^ n * ∫⁻ z, G z) := by
        gcongr
        exact lintegral_lintegral_lintegral_segment_le hGm
    _ = ENNReal.ofReal (n * 2 ^ n) * ∫⁻ x, ENNReal.ofReal (‖∇ f x‖ ^ 2) ∂torusVolume := by
        rw [hG_def, lintegral_indicator measurableSet_unitCube, ← mul_assoc,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]

/-- The `L²(𝕋ⁿ)` norm as a Lebesgue integral. -/
private theorem torusL2Norm_eq_lintegral {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hg : AEStronglyMeasurable g torusVolume) :
    torusL2Norm g = (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂torusVolume) ^ (1 / 2 : ℝ) := by
  change eLpNorm g 2 torusVolume = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

/-! ### The Poincaré–Wirtinger inequality -/

/-- **The Poincaré–Wirtinger inequality on `𝕋ⁿ`**, squared (l.1891–1892; graph node
`ext:poincare-torus`): `∫ (f − f̄)² ≤ C ∫ ‖∇f‖²` on the unit cell, with `f̄ = ∫ f` (the cell has
volume `1`) and `C` depending only on `n`, for every `C¹` function `f`. The proof gives
`C = n 2ⁿ`. -/
theorem exists_integral_sq_sub_integral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec n → ℝ, ContDiff ℝ 1 f →
      ∫ x, (f x - ∫ y, f y ∂torusVolume) ^ 2 ∂torusVolume ≤
        C * ∫ x, ‖∇ f x‖ ^ 2 ∂torusVolume := by
  refine ⟨n * 2 ^ n, by positivity, fun f hf => ?_⟩
  have h := lintegral_sq_sub_integral_le hf
  have hi1 : Integrable (fun x => (f x - ∫ y, f y ∂torusVolume) ^ 2) torusVolume :=
    (memLp_torus_of_continuous (hf.continuous.sub continuous_const)).integrable_sq
  have hi2 : Integrable (fun x => ‖∇ f x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous (continuous_gradient hf).norm).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).1 h

/-- **The Poincaré–Wirtinger inequality on `𝕋ⁿ`** in the source's form (l.1891–1892; graph node
`ext:poincare-torus`): `‖f − f̄‖_{L²(𝕋ⁿ)} ≤ C_n ‖∇f‖_{L²(𝕋ⁿ)}` for every `C¹` function `f`. The
proof gives `C_n = (n 2ⁿ)^{1/2}`. -/
theorem exists_torusL2Norm_sub_integral_le :
    ∃ C : ℝ≥0, ∀ f : Vec n → ℝ, ContDiff ℝ 1 f →
      torusL2Norm (fun x => f x - ∫ y, f y ∂torusVolume) ≤ C * torusL2Norm (∇ f) := by
  refine ⟨Real.toNNReal (n * 2 ^ n) ^ (1 / 2 : ℝ), fun f hf => ?_⟩
  have h := lintegral_sq_sub_integral_le hf
  have hc : Continuous fun x => f x - ∫ y, f y ∂torusVolume := hf.continuous.sub continuous_const
  rw [torusL2Norm_eq_lintegral hc.aestronglyMeasurable,
    torusL2Norm_eq_lintegral (continuous_gradient hf).aestronglyMeasurable,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  simp only [Real.norm_eq_abs, sq_abs]
  exact h

end StationaryKFP
