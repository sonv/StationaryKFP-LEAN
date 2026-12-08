/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Approximation.CorrectorNorm
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Torus.Bounded
import all StationaryKFP.Gaussian.Moments  -- for its private polynomial-growth API
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The size of the kinetic corrector

The kinetic corrector `g[a] = −y·(∇ₓa + c a) − ½ a (y⊗y − Id) : S` (`kineticCorrector`,
`eq:intro-corrector`, l.334–339) of `a ∈ H¹(𝕋ⁿ)` with weak gradient `Da` belongs to
`𝓗 = L²(M(y) dx dy)` (`gaussianPhaseMeasure`), and `‖g[a]‖_𝓗 ≤ C_b ‖a‖_{H¹}`: graph node
`lem:corrector-coercivity` of `main-ndim-projection.tex` (commit `1f1676f`), statement
l.1441–1450 with the bound at l.1448, where the proof says that the bound "follows because `c`
and `S` are bounded" (l.1489–1490). As in `sec:notation` (l.640–652), `C_b` depends only on `n`
and on `b`, here through bounds for `c = (D_x b) b` and `D_x b`, and
`‖a‖²_{H¹} = ‖a‖²_{L²} + ‖∇ₓa‖²_{L²}` (`h1Norm`). The identity `eq:corrector-norm` of this
node is `integral_kineticCorrector_sq` (`StationaryKFP.Approximation.CorrectorNorm`), and its
null case (`S ≡ 0` if and only if `b` is constant) is `strainRate_eq_zero_iff`
(`StationaryKFP.Approximation.StrainNull`).

*Membership.* With `w = ∇ₓa + c a`,
`g[a](x, y) = −∑ₗ wₗ(x) yₗ − ∑ᵢⱼ ½ a(x) Sᵢⱼ(x) (yᵢ yⱼ − δᵢⱼ)`
is a finite sum of products `F(x) Q(y)`. Each `F` is in `L²(𝕋ⁿ)`, because `a` and `Da` are and
`c` and `S` are bounded, being continuous and `ℤⁿ`-periodic. Each `Q` is in `L²(M dy)`, because
the polynomial moments of `M` are finite. A product `F(x) Q(y)` is in `𝓗 = L²(dx ⊗ M dy)` by
Tonelli's theorem.

*Bound.* Let `|c| ≤ C_c` and `‖D_x b‖ ≤ C_D` on `ℝⁿ`, so that `|Sᵢⱼ| ≤ C_D`. By
`eq:corrector-norm`, `‖g[a]‖²_𝓗 = ‖∇ₓa + c a‖²_{L²} + ½ ‖a S‖²_{L²}`, which is at most
`2 ‖∇ₓa‖²_{L²} + (2 C_c² + ½ n² C_D²) ‖a‖²_{L²} ≤ C_b² ‖a‖²_{H¹}` with
`C_b² = 2 + 2 C_c² + n² C_D²`. The constant is chosen before `a` and `Da`.

Only the square integrability of `a` and `Da` enters: neither the periodicity of `a` nor the
weak-gradient relation between `a` and `Da` is used. The private polynomial-growth API of
`StationaryKFP.Gaussian.Moments` is used through `import all`, as in
`StationaryKFP.Approximation.CorrectorNorm`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-! ### Square integrable functions and their norms -/

/-- The `L²` norm of a square integrable function is the square root of the integral of its
squared norm. -/
private theorem eLpNorm_two_eq_ofReal_sqrt {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  norm_num

/-- The `H¹` norm of `w ∈ H¹(𝕋ⁿ)` is `(∫ w² + ∫ |Dw|²)^{1/2}`. -/
private theorem h1Norm_eq_ofReal_sqrt_integral {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : MemLp w 2 torusVolume) (hDw : MemLp Dw 2 torusVolume) :
    h1Norm w Dw = ENNReal.ofReal
      (Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume)) := by
  have hX : 0 ≤ ∫ x, ‖w x‖ ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  have hY : 0 ≤ ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  rw [h1Norm, torusL2Norm, torusL2Norm, eLpNorm_two_eq_ofReal_sqrt hw,
    eLpNorm_two_eq_ofReal_sqrt hDw, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hX, Real.sq_sqrt hY,
    ← ENNReal.ofReal_add hX hY, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hX hY) (by norm_num),
    ← Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### Products of a function of `x` and a function of `y` -/

/-- A continuous function `Q` with `∫ Q² M dy < ∞` belongs to `L²(M dy)`. -/
private theorem memLp_two_gaussianVelocityMeasure {Q : Vec n → ℝ} (hQc : Continuous Q)
    (hQ : Integrable fun y => Q y * Q y * maxwellian y) :
    MemLp Q 2 gaussianVelocityMeasure := by
  refine (memLp_two_iff_integrable_sq hQc.aestronglyMeasurable).2 ?_
  rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
    measurable_ofReal_maxwellian (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hQ.congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul]
  ring

/-- The coordinate `yₗ` belongs to `L²(M dy)`. -/
private theorem memLp_coord_gaussianVelocityMeasure (l : Fin n) :
    MemLp (fun y : Vec n => y l) 2 gaussianVelocityMeasure :=
  memLp_two_gaussianVelocityMeasure (PiLp.continuous_apply 2 _ l)
    ((PolyGrowth.coord l).mul (.coord l)).integrable

/-- The Hermite quadratic `yᵢ yⱼ − δᵢⱼ` belongs to `L²(M dy)`. -/
private theorem memLp_hermiteQuadratic_gaussianVelocityMeasure (i j : Fin n) :
    MemLp (fun y : Vec n => hermiteQuadratic y i j) 2 gaussianVelocityMeasure :=
  memLp_two_gaussianVelocityMeasure (PolyGrowth.hermite i j).1
    ((PolyGrowth.hermite i j).mul (.hermite i j)).integrable

/-- A product `F(x) Q(y)` with `F ∈ L²(𝕋ⁿ)` and `Q ∈ L²(M dy)` belongs to `𝓗 = L²(dx ⊗ M dy)`,
by Tonelli's theorem. -/
private theorem memLp_mul_gaussianPhaseMeasure {F Q : Vec n → ℝ} (hF : MemLp F 2 torusVolume)
    (hQ : MemLp Q 2 gaussianVelocityMeasure) :
    MemLp (fun p : Vec n × Vec n => F p.1 * Q p.2) 2 gaussianPhaseMeasure := by
  rw [gaussianPhaseMeasure_eq_torusVolume_prod]
  refine (memLp_two_iff_integrable_sq
    (hF.aestronglyMeasurable.comp_fst.mul hQ.aestronglyMeasurable.comp_snd)).2 ?_
  simp only [Pi.mul_apply, mul_pow]
  exact hF.integrable_sq.mul_prod hQ.integrable_sq

/-! ### The corrector as a sum of products -/

/-- `g[a](x, y) = −∑ₗ wₗ(x) yₗ − ∑ᵢⱼ ½ a(x) Sᵢⱼ(x) (yᵢ yⱼ − δᵢⱼ)` with `w = ∇ₓa + c a`. -/
private theorem kineticCorrector_eq_sum (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) :
    kineticCorrector b a Da =
      -(fun p => ∑ l, (Da p.1 + a p.1 • acceleration b p.1) l * p.2 l)
        - fun p => ∑ i, ∑ j, 1 / 2 * a p.1 * strainRate b p.1 i j * hermiteQuadratic p.2 i j := by
  funext p
  simp only [kineticCorrector, Pi.sub_apply, Pi.neg_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Bounds for `D_x b` and `S` -/

/-- `|(D_x b)ᵢⱼ| ≤ ‖D_x b‖`. -/
private theorem abs_jacobianEntry_le (b : Vec n → Vec n) (x : Vec n) (i j : Fin n) :
    |jacobianEntry b x i j| ≤ ‖fderiv ℝ b x‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖jacobianEntry b x i j‖ ≤ ‖fderiv ℝ b x (EuclideanSpace.single j 1)‖ :=
        PiLp.norm_apply_le _ i
    _ ≤ ‖fderiv ℝ b x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Vec n)‖ :=
        (fderiv ℝ b x).le_opNorm _
    _ = ‖fderiv ℝ b x‖ := by simp

/-- `|Sᵢⱼ| ≤ ‖D_x b‖`. -/
private theorem abs_strainRate_le (b : Vec n → Vec n) (x : Vec n) (i j : Fin n) :
    |strainRate b x i j| ≤ ‖fderiv ℝ b x‖ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_jacobianEntry_le b x i j)
  obtain ⟨h₃, h₄⟩ := abs_le.1 (abs_jacobianEntry_le b x j i)
  rw [abs_le, strainRate]
  constructor <;> linarith

/-- The entries of the strain-rate tensor `S` of a smooth flow are continuous. -/
private theorem continuous_strainRate {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    Continuous fun x => strainRate b x i j := by
  have hJ (i j : Fin n) : Continuous fun x => jacobianEntry b x i j :=
    (PiLp.continuous_apply 2 _ i).comp
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ((hJ i j).add (hJ j i)).div_const 2

/-- `|u + t v|² ≤ 2 |u|² + 2 C² t²` when `|v| ≤ C`. -/
private theorem norm_add_smul_sq_le {u v : Vec n} {t C : ℝ} (hv : ‖v‖ ≤ C) :
    ‖u + t • v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * C ^ 2 * t ^ 2 := by
  have h : ‖u + t • v‖ ≤ ‖u‖ + |t| * C :=
    calc ‖u + t • v‖ ≤ ‖u‖ + ‖t • v‖ := norm_add_le _ _
      _ = ‖u‖ + |t| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u‖ + |t| * C := by gcongr
  calc ‖u + t • v‖ ^ 2 ≤ (‖u‖ + |t| * C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ 2 * ‖u‖ ^ 2 + 2 * (|t| * C) ^ 2 := by linarith [sq_nonneg (‖u‖ - |t| * C)]
    _ = 2 * ‖u‖ ^ 2 + 2 * C ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]; ring

/-- `∑ᵢⱼ (t Sᵢⱼ)² ≤ n² C² t²` when `|Sᵢⱼ| ≤ C`. -/
private theorem sum_sq_mul_strainRate_le {b : Vec n → Vec n} {x : Vec n} {C : ℝ}
    (hS : ∀ i j, |strainRate b x i j| ≤ C) (t : ℝ) :
    ∑ i, ∑ j, (t * strainRate b x i j) ^ 2 ≤ (n : ℝ) ^ 2 * C ^ 2 * t ^ 2 := by
  calc ∑ i, ∑ j, (t * strainRate b x i j) ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, C ^ 2 * t ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow, ← sq_abs (strainRate b x i j), mul_comm]
        gcongr
        exact hS i j
    _ = (n : ℝ) ^ 2 * C ^ 2 * t ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### The corrector is in `𝓗` -/

/-- **The corrector is in `𝓗`** (graph node `lem:corrector-coercivity`, statement l.1441–1450 of
`main-ndim-projection.tex`, whose norms `‖g[a]‖_𝓗` presuppose it; the proof uses that `c` and `S`
are bounded, l.1489–1490): for `a ∈ H¹(𝕋ⁿ)` with weak gradient `Da`, the kinetic corrector
`g[a]` of `eq:intro-corrector` (l.334–339) belongs to `𝓗 = L²(M(y) dx dy)`. -/
theorem memLp_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} {Da : Vec n → Vec n}
    (ha : IsPeriodicH1With a Da) :
    MemLp (kineticCorrector b a Da) 2 gaussianPhaseMeasure := by
  obtain ⟨-, -, ha2, hDa2, -⟩ := ha
  have hc : Continuous (acceleration b) := continuous_acceleration (hb.of_le (by simp))
  obtain ⟨Cc, hCc⟩ := hb_per.isPeriodic_acceleration.exists_norm_le hc
  obtain ⟨CD, hCD⟩ := hb_per.isPeriodic_fderiv.exists_norm_le (hb.continuous_fderiv (by simp))
  -- The factors of `x`: the coordinates of `w = ∇ₓa + c a` and the entries of `½ a S`.
  have hw : MemLp (fun x => Da x + a x • acceleration b x) 2 torusVolume := by
    refine hDa2.add (ha2.of_le_mul (c := Cc)
      (ha2.aestronglyMeasurable.smul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_))
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCc x) (norm_nonneg _)
  have hwl (l : Fin n) : MemLp (fun x => (Da x + a x • acceleration b x) l) 2 torusVolume :=
    hw.of_le ((PiLp.continuous_apply 2 _ l).comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun x => PiLp.norm_apply_le _ l)
  have haS (i j : Fin n) :
      MemLp (fun x => 1 / 2 * a x * strainRate b x i j) 2 torusVolume := by
    refine ha2.of_le_mul (c := CD) ((ha2.aestronglyMeasurable.const_mul _).mul
      (continuous_strainRate hb i j).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have hS := (abs_strainRate_le b x i j).trans (hCD x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos one_half_pos]
    calc 1 / 2 * |a x| * |strainRate b x i j| ≤ 1 * |a x| * CD := by gcongr; norm_num
      _ = CD * |a x| := by ring
  -- `g[a]` is a finite sum of products of these factors with `yₗ` and `yᵢ yⱼ − δᵢⱼ`.
  have h₁ : MemLp (fun p : Vec n × Vec n =>
      ∑ l, (Da p.1 + a p.1 • acceleration b p.1) l * p.2 l) 2 gaussianPhaseMeasure :=
    memLp_finsetSum _ fun l _ =>
      (memLp_mul_gaussianPhaseMeasure (hwl l) (memLp_coord_gaussianVelocityMeasure l) :)
  have h₂ : MemLp (fun p : Vec n × Vec n =>
      ∑ i, ∑ j, 1 / 2 * a p.1 * strainRate b p.1 i j * hermiteQuadratic p.2 i j) 2
      gaussianPhaseMeasure :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (memLp_mul_gaussianPhaseMeasure (haS i j)
        (memLp_hermiteQuadratic_gaussianVelocityMeasure i j) :)
  rw [kineticCorrector_eq_sum]
  exact h₁.neg.sub h₂

/-! ### The bound `‖g[a]‖_𝓗 ≤ C_b ‖a‖_{H¹}` -/

/-- **The bound for the corrector** (graph node `lem:corrector-coercivity`, statement l.1441–1450
of `main-ndim-projection.tex` with the bound at l.1448, proof l.1489–1490; the `H¹` norm and the
scope of `C_b`, l.640–652): there is a constant `C_b`, depending only on `n` and `b`, such that
`‖g[a]‖_𝓗 ≤ C_b ‖a‖_{H¹}` for every `a ∈ H¹(𝕋ⁿ)` with weak gradient `Da`. -/
theorem eLpNorm_kineticCorrector_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ C : ℝ, ∀ (a : Vec n → ℝ) (Da : Vec n → Vec n), IsPeriodicH1With a Da →
      eLpNorm (kineticCorrector b a Da) 2 gaussianPhaseMeasure ≤
        ENNReal.ofReal C * h1Norm a Da := by
  obtain ⟨Cc, hCc⟩ := hb_per.isPeriodic_acceleration.exists_norm_le
    (continuous_acceleration (hb.of_le (by simp)))
  obtain ⟨CD, hCD⟩ := hb_per.isPeriodic_fderiv.exists_norm_le (hb.continuous_fderiv (by simp))
  have hK : 0 ≤ 2 + 2 * Cc ^ 2 + (n : ℝ) ^ 2 * CD ^ 2 := by positivity
  refine ⟨Real.sqrt (2 + 2 * Cc ^ 2 + (n : ℝ) ^ 2 * CD ^ 2), fun a Da ha => ?_⟩
  have ha2 := ha.2.2.1
  have hDa2 := ha.2.2.2.1
  have hX : Integrable (fun x => a x ^ 2) torusVolume := ha2.integrable_sq
  have hY : Integrable (fun x => ‖Da x‖ ^ 2) torusVolume :=
    (memLp_two_iff_integrable_sq_norm hDa2.aestronglyMeasurable).1 hDa2
  rw [eLpNorm_two_eq_ofReal_sqrt (memLp_kineticCorrector hb hb_per ha),
    h1Norm_eq_ofReal_sqrt_integral ha2 hDa2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul hK]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  rw [integral_kineticCorrector_sq hb hb_per ha]
  -- The two terms of `eq:corrector-norm`, bounded with `|c| ≤ C_c` and `|Sᵢⱼ| ≤ C_D`.
  have h₁ : ∫ x, ‖Da x + a x • acceleration b x‖ ^ 2 ∂torusVolume ≤
      2 * ∫ x, ‖Da x‖ ^ 2 ∂torusVolume + 2 * Cc ^ 2 * ∫ x, a x ^ 2 ∂torusVolume := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hY.const_mul _) (hX.const_mul _)]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      ((hY.const_mul _).fun_add (hX.const_mul _))
      (Eventually.of_forall fun x => norm_add_smul_sq_le (hCc x))
  have h₂ : ∫ x, ∑ i, ∑ j, (a x * strainRate b x i j) ^ 2 ∂torusVolume ≤
      (n : ℝ) ^ 2 * CD ^ 2 * ∫ x, a x ^ 2 ∂torusVolume := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _)
      (hX.const_mul _)
      (Eventually.of_forall fun x =>
        sum_sq_mul_strainRate_le (fun i j => (abs_strainRate_le b x i j).trans (hCD x)) (a x))
  have hX0 : 0 ≤ ∫ x, a x ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  have hY0 : 0 ≤ ∫ x, ‖Da x‖ ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  linarith [mul_nonneg (sq_nonneg Cc) hY0,
    mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg CD)) hX0,
    mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg CD)) hY0]

end StationaryKFP
