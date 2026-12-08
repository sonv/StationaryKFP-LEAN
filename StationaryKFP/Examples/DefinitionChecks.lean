/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import Mathlib
public import StationaryKFP.Calculus.Coordinates
public import StationaryKFP.Examples.ConstantFlow
public import StationaryKFP.Torus.H1
public import StationaryKFP.Torus.Lattice

/-!
# Checks of the frozen definitions

Lemmas showing that the definitions in `StationaryKFP.Defs` denote the objects of
`main-ndim-projection.tex`: local equilibria `M_b a` have marginal `a` and flux `a b`, and
`‖M_b a‖_{L²(M_b⁻¹)} = ‖a‖_{L²}`; the centering map is an isometry onto `𝓗`; `h1Norm` is the
usual `H¹` norm; `sin(2π x₀)` is in `H¹(𝕋ⁿ)` with its classical gradient, and wrong weak gradients
are rejected; almost-everywhere statements refer to Lebesgue measure, and for periodic predicates
they may be checked on the unit cell; `divergence` is the trace of the Jacobian; local equilibria
satisfy the velocity part of `eq:stationary-kfp`. They were first proved among the checks made when
the definitions were approved (2026-11-10).

The smooth-function `H¹` lemmas of those checks, that a smooth periodic function is in `H¹(𝕋ⁿ)` with
its classical gradient (`isPeriodicH1With_gradient`, with `hasWeakGradient_gradient` and
`memLp_torus_of_continuous`), live in `StationaryKFP.Torus.H1`, for `C¹` functions. So do their
helpers `gradient_apply`, `isPeriodic_gradient` and `continuous_gradient` (the last for `C¹`
functions), in `StationaryKFP.Calculus.Coordinates`, and `measurableSet_unitCube`, in
`StationaryKFP.Torus.Lattice`. This module imports those three modules publicly and uses the library
versions.

This module imports all of Mathlib, so the root module `StationaryKFP` does not import it.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Moments of the standard Gaussian and of local equilibria -/

theorem maxwellian_neg (y : Vec n) : maxwellian (-y) = maxwellian y := by
  simp [maxwellian, norm_neg]

theorem integrable_maxwellian : Integrable (maxwellian : Vec n → ℝ) :=
  Integrable.of_integral_ne_zero (by rw [integral_maxwellian]; norm_num)

theorem integrable_exp_neg_quarter :
    Integrable (fun y : Vec n => Real.exp (-(1 / 4) * ‖y‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  positivity

theorem mul_exp_le (t : ℝ) : t * Real.exp (-t ^ 2 / 2) ≤ Real.exp (-(1 / 4) * t ^ 2) := by
  have h1 : t ≤ Real.exp (t ^ 2 / 4) := by
    have := Real.add_one_le_exp (t ^ 2 / 4)
    nlinarith [sq_nonneg (t / 2 - 1)]
  have h2 : Real.exp (-t ^ 2 / 2) = Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (t ^ 2 / 4) * Real.exp (-(1 / 4) * t ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (-(1 / 4) * t ^ 2)
  calc t * Real.exp (-t ^ 2 / 2)
      = (t * Real.exp (-(1 / 4) * t ^ 2)) * Real.exp (-(1 / 4) * t ^ 2) := by rw [h2]; ring
    _ ≤ (Real.exp (t ^ 2 / 4) * Real.exp (-(1 / 4) * t ^ 2)) * Real.exp (-(1 / 4) * t ^ 2) := by
        gcongr
    _ = Real.exp (-(1 / 4) * t ^ 2) := by rw [h3, one_mul]

theorem integrable_maxwellian_smul_self : Integrable (fun y : Vec n => maxwellian y • y) := by
  have hM : Continuous (maxwellian : Vec n → ℝ) := by unfold maxwellian; fun_prop
  refine (integrable_exp_neg_quarter.const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2))).mono'
    (hM.smul continuous_id).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (maxwellian_pos y).le]
  have hK : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  have := mul_exp_le ‖y‖
  calc maxwellian y * ‖y‖ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * (‖y‖ * Real.exp (-‖y‖ ^ 2 / 2)) := by
        simp only [maxwellian]; ring
    _ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 4) * ‖y‖ ^ 2) := by gcongr

/-- Odd Gaussian moment: `∫ y M(y) dy = 0`. -/
theorem integral_maxwellian_smul_self : ∫ y : Vec n, maxwellian y • y = 0 := by
  have h := integral_neg_eq_self (fun y : Vec n => maxwellian y • y) volume
  have hneg : ∀ y : Vec n, maxwellian (-y) • (-y) = -(maxwellian y • y) := by
    intro y; rw [maxwellian_neg, smul_neg]
  simp only [hneg, integral_neg] at h
  set I := ∫ y : Vec n, maxwellian y • y
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel I
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **(b)** The marginal of a local equilibrium `M_b a` is `a`. -/
theorem marginal_localEquilibrium (b : Vec n → Vec n) (a : Vec n → ℝ) (x : Vec n) :
    marginal (fun p => localMaxwellian b p * a p.1) x = a x := by
  simp only [marginal, localMaxwellian]
  rw [integral_mul_const, integral_sub_right_eq_self (μ := volume) maxwellian (b x),
    integral_maxwellian, one_mul]

/-- **(c)** The flux of a local equilibrium `M_b a` is `a b`. -/
theorem flux_localEquilibrium (b : Vec n → Vec n) (a : Vec n → ℝ) (x : Vec n) :
    flux (fun p => localMaxwellian b p * a p.1) x = a x • b x := by
  simp only [flux, localMaxwellian]
  have h1 : ∀ v : Vec n, (maxwellian (v - b x) * a x) • v = a x • (maxwellian (v - b x) • v) := by
    intro v; rw [mul_comm, mul_smul]
  simp_rw [h1]
  rw [integral_smul]
  congr 1
  have h2 := integral_add_right_eq_self (μ := volume)
    (fun v : Vec n => maxwellian (v - b x) • v) (b x)
  rw [← h2]
  simp only [add_sub_cancel_right, smul_add]
  rw [integral_add integrable_maxwellian_smul_self (integrable_maxwellian.smul_const _),
    integral_maxwellian_smul_self, integral_smul_const, integral_maxwellian, one_smul, zero_add]

/-- **(e)** On `L²` data, `h1Norm w Dw = (∫ w² + ∫ |Dw|²)^{1/2}`. -/
theorem torusL2Norm_sq {F : Type} [NormedAddCommGroup F] (f : Vec n → F)
    (hf : MemLp f 2 torusVolume) :
    torusL2Norm f ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂torusVolume) := by
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂torusVolume := integral_nonneg fun x => by positivity
  rw [torusL2Norm, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem h1Norm_eq_ofReal_sqrt (w : Vec n → ℝ) (Dw : Vec n → Vec n) (hw : MemLp w 2 torusVolume)
    (hDw : MemLp Dw 2 torusVolume) :
    h1Norm w Dw = ENNReal.ofReal
      (Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume)) := by
  rw [h1Norm, torusL2Norm_sq w hw, torusL2Norm_sq Dw hDw,
    ← ENNReal.ofReal_add (integral_nonneg fun x => by positivity)
      (integral_nonneg fun x => by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

/-- **(f)** `∀ᵐ x` on `Vec n` is Lebesgue-almost-everywhere on `ℝⁿ` (coordinates). -/
theorem ae_vec_iff_lebesgue (P : Vec n → Prop) :
    (∀ᵐ x : Vec n, P x) ↔ ∀ᵐ y : Fin n → ℝ, P (WithLp.toLp 2 y) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.ae_map_iff

theorem isFirstIntegral_iff_lebesgue (b : Vec n → Vec n) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) :
    IsFirstIntegral b φ Dφ ↔ IsPeriodicH1With φ Dφ ∧
      ∀ᵐ y : Fin n → ℝ, ⟪b (WithLp.toLp 2 y), Dφ (WithLp.toLp 2 y)⟫ = 0 := by
  rw [IsFirstIntegral, ae_vec_iff_lebesgue]

theorem ae_eq_vec_iff_lebesgue (f g : Vec n → ℝ) :
    f =ᵐ[volume] g ↔ ∀ᵐ y : Fin n → ℝ, f (WithLp.toLp 2 y) = g (WithLp.toLp 2 y) :=
  ae_vec_iff_lebesgue (fun x => f x = g x)

/-- `volume` on `Vec n` gives every open box its Euclidean volume (so it is Lebesgue measure). -/
theorem volume_box (a c : Fin n → ℝ) :
    volume {x : Vec n | ∀ i, x i ∈ Ioo (a i) (c i)} = ∏ i, ENNReal.ofReal (c i - a i) := by
  have h : {x : Vec n | ∀ i, x i ∈ Ioo (a i) (c i)} =
      WithLp.ofLp ⁻¹' Set.pi Set.univ fun i => Ioo (a i) (c i) := by
    ext x; simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

/-! ## The isometry `‖M_b a‖_{L²(M_b⁻¹)} = ‖a‖_{L²}` -/

theorem measurable_localMaxwellian {b : Vec n → Vec n} (hb : Measurable b) :
    Measurable (localMaxwellian b) := by
  have hM : Continuous (maxwellian : Vec n → ℝ) := by unfold maxwellian; fun_prop
  exact hM.measurable.comp (measurable_snd.sub (hb.comp measurable_fst))

theorem phaseVolume_eq_prod :
    (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
  rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

theorem weightedL2Norm_localEquilibrium (b : Vec n → Vec n) (hb : Measurable b)
    (a : Vec n → ℝ) (ha : Measurable a) :
    weightedL2Norm b (fun p => localMaxwellian b p * a p.1) = torusL2Norm a := by
  have hMb := measurable_localMaxwellian hb
  have hΨ : Measurable (fun p : Vec n × Vec n => localMaxwellian b p * a p.1) :=
    hMb.mul (ha.comp measurable_fst)
  rw [weightedL2Norm, torusL2Norm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hΨ.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ha.aestronglyMeasurable]
  congr 1
  have hd : Measurable fun p : Vec n × Vec n => ENNReal.ofReal ((localMaxwellian b p)⁻¹) :=
    hMb.inv.ennreal_ofReal
  rw [inverseMaxwellianMeasure, lintegral_withDensity_eq_lintegral_mul _ hd
    (hΨ.enorm.pow_const _)]
  have hpt : ∀ p : Vec n × Vec n, ENNReal.ofReal ((localMaxwellian b p)⁻¹) *
      ‖localMaxwellian b p * a p.1‖ₑ ^ (2 : ℝ≥0∞).toReal =
      ENNReal.ofReal (localMaxwellian b p) * ‖a p.1‖ₑ ^ (2 : ℝ≥0∞).toReal := by
    intro p
    have hpos : 0 < localMaxwellian b p := maxwellian_pos _
    simp only [ENNReal.toReal_ofNat]
    rw [enorm_mul, Real.enorm_of_nonneg hpos.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hpos.le (by norm_num),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]
    congr 2
    rw [Real.rpow_two]; field_simp
  simp_rw [Pi.mul_apply, hpt]
  have hm2 : Measurable fun p : Vec n × Vec n =>
      ENNReal.ofReal (localMaxwellian b p) * ‖a p.1‖ₑ ^ (2 : ℝ≥0∞).toReal :=
    hMb.ennreal_ofReal.mul ((ha.comp measurable_fst).enorm.pow_const _)
  rw [phaseVolume_eq_prod, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [localMaxwellian]
  have hMm : Measurable fun v : Vec n => ENNReal.ofReal (maxwellian (v - b x)) := by
    have hM : Continuous (maxwellian : Vec n → ℝ) := by unfold maxwellian; fun_prop
    exact (hM.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [lintegral_mul_const _ hMm,
    lintegral_sub_right_eq_self (fun v => ENNReal.ofReal (maxwellian v)) (b x),
    ← ofReal_integral_eq_lintegral_ofReal integrable_maxwellian
      (ae_of_all _ fun v => (maxwellian_pos v).le), integral_maxwellian, ENNReal.ofReal_one,
    one_mul]

/-! ## The centering map is an isometry `L²(M_b⁻¹) → 𝓗` (`eq:centered-isometry`) -/

theorem weightedL2Norm_eq_centered (b : Vec n → Vec n) (hb : Measurable b)
    (Ψ : Vec n × Vec n → ℝ) (hΨ : Measurable Ψ) :
    weightedL2Norm b Ψ =
      eLpNorm (fun p => Ψ (p.1, b p.1 + p.2) / maxwellian p.2) 2 gaussianPhaseMeasure := by
  have hMc : Continuous (maxwellian : Vec n → ℝ) := by unfold maxwellian; fun_prop
  have hMb := measurable_localMaxwellian hb
  have hΦ : Measurable (fun p : Vec n × Vec n => Ψ (p.1, b p.1 + p.2) / maxwellian p.2) :=
    (hΨ.comp (measurable_fst.prodMk ((hb.comp measurable_fst).add measurable_snd))).div
      (hMc.measurable.comp measurable_snd)
  rw [weightedL2Norm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hΨ.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hΦ.aestronglyMeasurable]
  congr 1
  have hd : Measurable fun p : Vec n × Vec n => ENNReal.ofReal ((localMaxwellian b p)⁻¹) :=
    hMb.inv.ennreal_ofReal
  have hd' : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
    (hMc.measurable.comp measurable_snd).ennreal_ofReal
  rw [inverseMaxwellianMeasure, gaussianPhaseMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hd (hΨ.enorm.pow_const _),
    lintegral_withDensity_eq_lintegral_mul _ hd' (hΦ.enorm.pow_const _)]
  have hm1 : Measurable fun p : Vec n × Vec n =>
      ENNReal.ofReal ((localMaxwellian b p)⁻¹) * ‖Ψ p‖ₑ ^ (2 : ℝ≥0∞).toReal :=
    hd.mul (hΨ.enorm.pow_const _)
  have hm2 : Measurable fun p : Vec n × Vec n =>
      ENNReal.ofReal (maxwellian p.2) *
        ‖Ψ (p.1, b p.1 + p.2) / maxwellian p.2‖ₑ ^ (2 : ℝ≥0∞).toReal :=
    hd'.mul (hΦ.enorm.pow_const _)
  simp only [Pi.mul_apply]
  rw [phaseVolume_eq_prod, lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_add_right_eq_self (μ := volume) _ (b x)]
  refine lintegral_congr fun y => ?_
  simp only [localMaxwellian, add_sub_cancel_right, ENNReal.toReal_ofNat]
  have hpos : 0 < maxwellian y := maxwellian_pos y
  rw [add_comm y (b x), Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hpos.le]
  congr 1
  rw [Real.rpow_two, Real.rpow_two, abs_div, abs_of_pos hpos, div_pow, sq_abs]
  field_simp

/-! ## The classical gradient of a smooth periodic function is its weak gradient

This check, `isPeriodicH1With_gradient`, is proved in `StationaryKFP.Torus.H1` (see the module
docstring). The lemmas below were auxiliary to it. -/

example (x : Vec n) (i : Fin n) : EuclideanSpace.proj i x = x i := rfl

theorem isFiniteMeasure_torusVolume : IsFiniteMeasure (torusVolume : Measure (Vec n)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩

theorem unitCube_subset_compact : ∃ K : Set (Vec n), IsCompact K ∧ unitCube ⊆ K := by
  refine ⟨WithLp.toLp 2 '' Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1),
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _), ?_⟩
  intro x hx
  exact ⟨WithLp.ofLp x, fun i _ => Ioo_subset_Icc_self (hx i), by simp⟩

theorem integral_apply_vec {f : Vec n → Vec n} (hf : Integrable f) (i : Fin n) :
    (∫ x, f x) i = ∫ x, f x i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : Vec n →L[ℝ] ℝ).integral_comp_comm hf).symm

/-! ## For periodic predicates, a.e. on `ℝⁿ` is a.e. on the cell -/

theorem volume_halfOpenCube :
    volume {x : Vec n | ∀ i, x i ∈ Ico (0 : ℝ) 1} = 1 := by
  have h : {x : Vec n | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
      WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ => Ico (0 : ℝ) 1 := by
    ext x; simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

theorem ae_of_ae_torus_of_periodic {P : Vec n → Prop}
    (hP : ∀ z x, P (x + latticeVec z) ↔ P x) (h : ∀ᵐ x ∂torusVolume, P x) : ∀ᵐ x, P x := by
  rw [ae_restrict_iff' measurableSet_unitCube] at h
  set H : Set (Vec n) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1} with hHdef
  have hsub : (unitCube : Set (Vec n)) ⊆ H := fun x hx i => Ioo_subset_Ico_self (hx i)
  have hdiff : volume (H \ unitCube) = 0 := by
    rw [measure_sdiff hsub measurableSet_unitCube.nullMeasurableSet
      (by rw [volume_unitCube]; simp), volume_halfOpenCube, volume_unitCube]
    simp
  have hHS : ∀ᵐ x, x ∈ H → P x := by
    have h2 : ∀ᵐ x, x ∉ H \ unitCube := measure_eq_zero_iff_ae_notMem.mp hdiff
    filter_upwards [h, h2] with x h1 h2 hxH
    exact h1 (by_contra fun hc => h2 ⟨hxH, hc⟩)
  have htrans : ∀ z : Fin n → ℤ, ∀ᵐ x, x - latticeVec z ∈ H → P x := by
    intro z
    have h3 := (measurePreserving_sub_right volume (latticeVec z)).quasiMeasurePreserving.ae hHS
    filter_upwards [h3] with x hx hxH
    have h4 := hx hxH
    rwa [← hP z (x - latticeVec z), sub_add_cancel] at h4
  filter_upwards [ae_all_iff.mpr htrans] with x hx
  apply hx (fun i => ⌊x i⌋)
  intro i
  simp only [latticeVec, PiLp.sub_apply]
  rw [← Int.fract]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem ae_iff_ae_torus_of_periodic {P : Vec n → Prop}
    (hP : ∀ z x, P (x + latticeVec z) ↔ P x) : (∀ᵐ x, P x) ↔ ∀ᵐ x ∂torusVolume, P x :=
  ⟨fun h => ae_restrict_of_ae h, ae_of_ae_torus_of_periodic hP⟩

/-- For periodic `f, g`, `f =ᵐ[volume] g` on `ℝⁿ` is equality in `L²(𝕋ⁿ)`. -/
theorem ae_eq_iff_ae_eq_torus {f g : Vec n → ℝ} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    f =ᵐ[volume] g ↔ f =ᵐ[torusVolume] g :=
  ae_iff_ae_torus_of_periodic (P := fun x => f x = g x) fun z x => by rw [hf z x, hg z x]

/-! ## Rejected weak gradients and concrete instances -/

/-- `HasWeakGradient` is not vacuous: test functions exist (`∞` is `C^∞`, not `ω`), so a wrong
gradient is rejected. -/
theorem not_hasWeakGradient_zero_const {e : Vec n} (he : e ≠ 0) :
    ¬ HasWeakGradient (fun _ => (0 : ℝ)) (fun _ => e) := by
  intro h
  let f : ContDiffBump (0 : Vec n) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 := h f f.contDiff f.hasCompactSupport
  simp only [zero_smul, integral_zero, integral_smul_const] at h1
  have hpos := f.integral_pos (μ := volume)
  have h2 : (∫ x, f x) • e = 0 := by rw [← neg_eq_zero, ← h1]
  rcases smul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 hpos.ne'
  · exact he h0

/-- A concrete non-constant instance of (a): `w(x) = sin(2π x₀)` on `ℝⁿ`, `n ≥ 1`. -/
theorem isPeriodicH1With_sin (hn : 1 ≤ n) :
    IsPeriodicH1With (fun x : Vec n => Real.sin (2 * Real.pi * x ⟨0, hn⟩))
      (∇ fun x : Vec n => Real.sin (2 * Real.pi * x ⟨0, hn⟩)) := by
  refine isPeriodicH1With_gradient ?_ ?_
  · have : ContDiff ℝ ∞ fun x : Vec n => x ⟨0, hn⟩ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).contDiff
    exact (Real.contDiff_sin.comp (contDiff_const.mul this)).of_le (by simp)
  · intro z x
    simp only [latticeVec, PiLp.add_apply]
    rw [show 2 * Real.pi * (x ⟨0, hn⟩ + (z ⟨0, hn⟩ : ℝ)) =
        2 * Real.pi * x ⟨0, hn⟩ + (z ⟨0, hn⟩ : ℤ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi _ _

/-- For a constant flow the selected limit of `IsSelectedLimit` is the constant `1` (consistent with
the constant-`b` clause of Theorem 1.1). -/
theorem isSelectedLimit_const (b₀ : Vec n) :
    IsSelectedLimit (fun _ => b₀) (fun _ => 1) (fun _ => 0) := by
  have hg : (∇ fun _ : Vec n => (1 : ℝ)) = fun _ => 0 := by
    funext x; simp [gradient]
  have hH1 : IsPeriodicH1With (fun _ : Vec n => (1 : ℝ)) (fun _ => 0) := by
    rw [← hg]
    exact isPeriodicH1With_gradient contDiff_const (fun _ _ => rfl)
  have hacc : acceleration (fun _ : Vec n => b₀) = fun _ => 0 := by
    funext x; simp [acceleration]
  refine ⟨⟨hH1, ae_of_all _ fun x => by simp⟩, ?_, fun φ Dφ _ => ?_⟩
  · simp [Measure.real, volume_unitCube]
  · simp [hacc]

/-! ## Further corollaries -/

/-- `ContDiff ℝ ∞` in the frozen definitions and statements is `C^∞` (not analytic `ω`). -/
example : (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl

/-- Sanity check of `divergence`: `∇·x = n`. -/
theorem divergence_id (x : Vec n) : divergence (fun y => y) x = n := by
  simp [divergence]

/-- `Πφ = m`: the marginal is the Gaussian average of the centered profile (no hypotheses). -/
theorem marginal_eq_gaussian_average (b : Vec n → Vec n) (ρ : Vec n × Vec n → ℝ) (x : Vec n) :
    marginal ρ x = ∫ y, centeredProfile b ρ (x, y) * maxwellian y := by
  simp only [marginal, centeredProfile]
  rw [← integral_add_right_eq_self (μ := volume) (fun v => ρ (x, v)) (b x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [div_mul_cancel₀ _ (maxwellian_pos y).ne', add_comm]

/-- First identity of `eq:centered-isometry`: `‖ρ − M_b a‖_{L²(M_b⁻¹)} = ‖φ − a‖_𝓗`. -/
theorem weightedL2Norm_sub_localEquilibrium (b : Vec n → Vec n) (hb : Measurable b)
    (ρ : Vec n × Vec n → ℝ) (hρ : Measurable ρ) (a : Vec n → ℝ) (ha : Measurable a) :
    weightedL2Norm b (fun p => ρ p - localMaxwellian b p * a p.1) =
      eLpNorm (fun p => centeredProfile b ρ p - a p.1) 2 gaussianPhaseMeasure := by
  have hΨ : Measurable fun p : Vec n × Vec n => ρ p - localMaxwellian b p * a p.1 :=
    hρ.sub ((measurable_localMaxwellian hb).mul (ha.comp measurable_fst))
  rw [weightedL2Norm_eq_centered b hb _ hΨ]
  congr 1
  funext p
  simp only [centeredProfile, localMaxwellian, add_sub_cancel_left]
  field_simp [(maxwellian_pos p.2).ne']

/-- With periodic `b`, the `∀ᵐ` in `IsFirstIntegral` may equivalently be taken on the cell. -/
theorem isFirstIntegral_iff_torus {b : Vec n → Vec n} (hb : IsPeriodic b) (φ : Vec n → ℝ)
    (Dφ : Vec n → Vec n) :
    IsFirstIntegral b φ Dφ ↔ IsPeriodicH1With φ Dφ ∧ ∀ᵐ x ∂torusVolume, ⟪b x, Dφ x⟫ = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ae_restrict_of_ae h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ae_of_ae_torus_of_periodic (fun z x => by rw [hb z x, h1.2.1 z x]) h2⟩

/-! ## Operators: `divergence` is the Jacobian trace; local equilibria kill the velocity terms -/

/-- `divergence F x` is the trace of the Jacobian `D F(x)` (basis-free meaning of `∇·F`). -/
theorem divergence_eq_trace (F : Vec n → Vec n) (x : Vec n) :
    divergence F x = LinearMap.trace ℝ (Vec n) (fderiv ℝ F x : Vec n →ₗ[ℝ] Vec n) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [divergence, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_single_left]
  simp

/-- The transport term of `stationaryKFPOperator` is `v·∇ₓρ`. -/
theorem divergence_smul_const (g : Vec n → ℝ) (v x : Vec n) (hg : DifferentiableAt ℝ g x) :
    divergence (fun x' => g x' • v) x = fderiv ℝ g x v := by
  simp only [divergence]
  rw [fderiv_smul_const hg]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem hasFDerivAt_maxwellian_shift_mul (c₀ : Vec n) (α : ℝ) (v : Vec n) :
    HasFDerivAt (fun v' : Vec n => maxwellian (v' - c₀) * α)
      ((-(maxwellian (v - c₀) * α)) • innerSL ℝ (v - c₀)) v := by
  have h := ((hasFDerivAt_maxwellian (v - c₀)).comp v
    (hasFDerivAt_sub_const (𝕜 := ℝ) c₀)).mul_const α
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  ring

theorem divergence_maxwellian_drift_mul (c₀ : Vec n) (α : ℝ) (v : Vec n) :
    divergence (fun v' : Vec n => (maxwellian (v' - c₀) * α) • (c₀ - v')) v =
      ∑ i : Fin n, (maxwellian (v - c₀) * α * ((v - c₀) i) ^ 2 - maxwellian (v - c₀) * α) := by
  have h : HasFDerivAt (fun v' : Vec n => (maxwellian (v' - c₀) * α) • (c₀ - v')) _ v :=
    (hasFDerivAt_maxwellian_shift_mul c₀ α v).smul ((hasFDerivAt_id v).const_sub c₀)
  simp only [divergence]
  rw [h.fderiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  ring

theorem laplacian_maxwellian_shift_mul (c₀ : Vec n) (α : ℝ) (v : Vec n) :
    Δ (fun v' : Vec n => maxwellian (v' - c₀) * α) v =
      ∑ i : Fin n, (maxwellian (v - c₀) * α * ((v - c₀) i) ^ 2 - maxwellian (v - c₀) * α) := by
  have hD : fderiv ℝ (fun v : Vec n => maxwellian (v - c₀) * α) =
      fun v => (-(maxwellian (v - c₀) * α)) • innerSL ℝ (v - c₀) :=
    funext fun v => (hasFDerivAt_maxwellian_shift_mul c₀ α v).fderiv
  have hL : HasFDerivAt (fun v : Vec n => innerSL ℝ (v - c₀))
      ((innerSL ℝ : Vec n →L[ℝ] Vec n →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ (Vec n))) v :=
    (innerSL ℝ : Vec n →L[ℝ] Vec n →L[ℝ] ℝ).hasFDerivAt.comp v
      (hasFDerivAt_sub_const (𝕜 := ℝ) c₀)
  have h2 : HasFDerivAt (fun v : Vec n => (-(maxwellian (v - c₀) * α)) • innerSL ℝ (v - c₀))
      _ v := (hasFDerivAt_maxwellian_shift_mul c₀ α v).neg.smul hL
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, hD, h2.fderiv]
  simp [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right]
  ring

/-- Source lines 263-264: "The velocity terms of eq:stationary-kfp vanish when we substitute in
`M_b a`, for any function `a = a(x)`": only the transport term `∇ₓ·(v M_b a)` survives. -/
theorem stationaryKFPOperator_localEquilibrium (b : Vec n → Vec n) (a : Vec n → ℝ) (ε : ℝ)
    (x v : Vec n) :
    stationaryKFPOperator b ε (fun p => localMaxwellian b p * a p.1) x v =
      divergence (fun x' => (localMaxwellian b (x', v) * a x') • v) x := by
  simp only [stationaryKFPOperator, localMaxwellian]
  rw [divergence_maxwellian_drift_mul, laplacian_maxwellian_shift_mul]
  ring

end StationaryKFP
