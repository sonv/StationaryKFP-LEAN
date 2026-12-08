/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Approximation.CorrectorMoments
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.Moments
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Mass and flux of the first-order profile

Graph node `eq:Q-flux` of `main-ndim-projection.tex` (commit `1f1676f`, statement l.1367–1374):
for a spatial density `a` with gradient `Da`, the first-order profile `M(y) (a + ε g[a])`, written
in the centered variables `(x, y)` with the kinetic corrector `g[a]` (`kineticCorrector`), has
spatial density `a`, `∫ M(y) (a + ε g[a]) dy = a` (l.1367), and physical flux
`∫ (b + y) M(y) (a + ε g[a]) dy = b a − ε (∇_x a + c a) = F a − ε ∇_x a` (display l.1369–1374),
where `F = b − ε c` is the corrected drift (`correctedDrift`).

Both identities follow by linearity ("Consequently", l.1367) from the corrector moments
`Π g[a] = 0` and `∫ y M g[a] dy = −(∇_x a + c a)` of graph node `eq:g-corrector-moments`
(l.1351–1366, `StationaryKFP.Approximation.CorrectorMoments`), and from the Gaussian moments
`∫ M dy = 1` and `∫ y M dy = 0` of graph node `ext:gaussian-moments` (`integral_maxwellian`, and
`integral_coord_mul_maxwellian` coordinatewise). For fixed `x`, `g[a](x, ·)` is a polynomial of
degree two in `y`, so every integrand is integrable by the finiteness of the polynomial moments of
`M` (`integrable_one_add_norm_pow_mul_maxwellian`).

The identities hold at each `x` for arbitrary functions `a` and `Da` and every real `ε`: neither
the smoothness of `a` (l.1312), nor `ε > 0`, nor the incompressibility of `b` is used.
-/

public section

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Integrability against the standard Gaussian -/

/-- A continuous function of polynomial growth is integrable against the standard Gaussian. -/
private theorem integrable_maxwellian_smul_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Vec n → E} (hG : Continuous G) {m : ℕ} {C : ℝ}
    (hC : ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ m) :
    Integrable fun y => maxwellian y • G y := by
  refine ((integrable_one_add_norm_pow_mul_maxwellian m).const_mul C).mono'
    (contDiff_maxwellian.continuous.smul hG).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (maxwellian_pos y).le, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC y) (maxwellian_pos y).le

/-- `|yᵢ yⱼ − δᵢⱼ| ≤ (1 + |y|)²`. -/
private theorem abs_hermiteQuadratic_le (y : Vec n) (i j : Fin n) :
    |hermiteQuadratic y i j| ≤ (1 + ‖y‖) ^ 2 := by
  have hi : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  have hj : |y j| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y j
  have hδ : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  calc |hermiteQuadratic y i j| ≤ |y i * y j| + |(if i = j then (1 : ℝ) else 0)| := abs_sub _ _
    _ ≤ ‖y‖ * ‖y‖ + 1 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) hδ
    _ ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]

private theorem continuous_kineticCorrector (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) : Continuous fun y => kineticCorrector b a Da (x, y) := by
  simp only [kineticCorrector, hermiteQuadratic]
  fun_prop

/-- For fixed `x`, the corrector `g[a](x, ·)` grows at most quadratically in `y`. -/
private theorem exists_abs_kineticCorrector_le (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) :
    ∃ C, ∀ y, |kineticCorrector b a Da (x, y)| ≤ C * (1 + ‖y‖) ^ 2 := by
  refine ⟨‖Da x + a x • acceleration b x‖ + 1 / 2 * |a x| * ∑ i, ∑ j, |strainRate b x i j|,
    fun y => ?_⟩
  have hy : ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
  have h₁ : |⟪y, Da x + a x • acceleration b x⟫| ≤
      ‖Da x + a x • acceleration b x‖ * (1 + ‖y‖) ^ 2 := by
    rw [mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have h₂ : |∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j| ≤
      (1 + ‖y‖) ^ 2 * ∑ i, ∑ j, |strainRate b x i j| := by
    calc _ ≤ ∑ i, |∑ j, hermiteQuadratic y i j * strainRate b x i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |hermiteQuadratic y i j * strainRate b x i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (1 + ‖y‖) ^ 2 * |strainRate b x i j| := by
          gcongr with i _ j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_hermiteQuadratic_le y i j) (abs_nonneg _)
      _ = (1 + ‖y‖) ^ 2 * ∑ i, ∑ j, |strainRate b x i j| := by simp only [Finset.mul_sum]
  have e : kineticCorrector b a Da (x, y) = -⟪y, Da x + a x • acceleration b x⟫
      - 1 / 2 * a x * ∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j := rfl
  rw [e]
  calc _ ≤ |-⟪y, Da x + a x • acceleration b x⟫|
        + |1 / 2 * a x * ∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j| := abs_sub _ _
    _ = |⟪y, Da x + a x • acceleration b x⟫|
        + 1 / 2 * |a x| * |∑ i, ∑ j, hermiteQuadratic y i j * strainRate b x i j| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ ‖Da x + a x • acceleration b x‖ * (1 + ‖y‖) ^ 2
        + 1 / 2 * |a x| * ((1 + ‖y‖) ^ 2 * ∑ i, ∑ j, |strainRate b x i j|) := by gcongr
    _ = _ := by ring

private theorem integrable_maxwellian_mul_kineticCorrector (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x : Vec n) :
    Integrable fun y => maxwellian y * kineticCorrector b a Da (x, y) := by
  obtain ⟨C, hC⟩ := exists_abs_kineticCorrector_le b a Da x
  exact integrable_maxwellian_smul_of_le (continuous_kineticCorrector b a Da x)
    fun y => (Real.norm_eq_abs _).trans_le (hC y)

private theorem integrable_maxwellian_smul_id : Integrable fun y : Vec n => maxwellian y • y :=
  integrable_maxwellian_smul_of_le (G := fun y => y) continuous_id' (m := 1) (C := 1) fun y => by
    simp only [pow_one, one_mul]
    linarith [norm_nonneg y]

private theorem integrable_maxwellian_mul_kineticCorrector_smul (b : Vec n → Vec n)
    (a : Vec n → ℝ) (Da : Vec n → Vec n) (x : Vec n) :
    Integrable fun y => (maxwellian y * kineticCorrector b a Da (x, y)) • y := by
  obtain ⟨C, hC⟩ := exists_abs_kineticCorrector_le b a Da x
  have h := integrable_maxwellian_smul_of_le (G := fun y => kineticCorrector b a Da (x, y) • y)
    ((continuous_kineticCorrector b a Da x).smul continuous_id') (m := 3) (C := C) fun y => by
      have h1 : ‖y‖ ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      calc ‖kineticCorrector b a Da (x, y) • y‖ = |kineticCorrector b a Da (x, y)| * ‖y‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ C * (1 + ‖y‖) ^ 2 * (1 + ‖y‖) :=
            mul_le_mul (hC y) h1 (norm_nonneg y) ((abs_nonneg _).trans (hC y))
        _ = C * (1 + ‖y‖) ^ 3 := by ring
  simpa only [smul_smul] using h

/-! ### The first moment of the standard Gaussian -/

/-- `∫ y M dy = 0`, coordinatewise the first moments `∫ yₖ M dy = 0` of graph node
`ext:gaussian-moments`. -/
private theorem integral_maxwellian_smul_id : ∫ y : Vec n, maxwellian y • y = 0 := by
  ext k
  rw [eval_integral_piLp integrable_maxwellian_smul_id.eval_piLp k]
  simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_comm] using
    integral_coord_mul_maxwellian k

/-! ### Mass and flux of the first-order profile -/

/-- **Spatial density of the first-order profile** (graph node `eq:Q-flux`,
`main-ndim-projection.tex` l.1367–1374, the density clause at l.1367): the profile
`M(y) (a + ε g[a])` has spatial density `a`, `∫ M(y) (a + ε g[a](x, y)) dy = a(x)`, because
`∫ M dy = 1` and `Π g[a] = 0` (`eq:g-corrector-moments`). It holds at every `x` for arbitrary
`a`, `Da` and `ε`. -/
theorem integral_maxwellian_mul_profile (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (ε : ℝ) (x : Vec n) :
    ∫ y : Vec n, maxwellian y * (a x + ε * kineticCorrector b a Da (x, y)) = a x := by
  have hM : Integrable (maxwellian : Vec n → ℝ) := by
    simpa using integrable_one_add_norm_pow_mul_maxwellian (n := n) 0
  have hproj : ∫ y, maxwellian y * kineticCorrector b a Da (x, y) = 0 := by
    have h : ∫ y, kineticCorrector b a Da (x, y) * maxwellian y = 0 :=
      maxwellianProjection_kineticCorrector b a Da x
    simpa only [mul_comm] using h
  have e : (fun y : Vec n => maxwellian y * (a x + ε * kineticCorrector b a Da (x, y))) =
      fun y => a x * maxwellian y + ε * (maxwellian y * kineticCorrector b a Da (x, y)) := by
    funext y
    ring
  rw [e, integral_add (hM.const_mul _)
      ((integrable_maxwellian_mul_kineticCorrector b a Da x).const_mul _),
    integral_const_mul, integral_const_mul, integral_maxwellian, hproj, mul_zero, add_zero, mul_one]

/-- **Corrected flux of the first-order profile** (graph node `eq:Q-flux`,
`main-ndim-projection.tex` l.1367–1374, display l.1369–1374): the first-order profile
`M(y) (a + ε g[a])` has physical flux
`∫ (b + y) M(y) (a + ε g[a]) dy = b a − ε (∇_x a + c a) = F a − ε ∇_x a`, with the corrected drift
`F = b − ε c` (`correctedDrift`) and `Da` in place of `∇_x a`. It holds at every `x` for arbitrary
`a`, `Da` and `ε`. -/
theorem integral_maxwellian_mul_profile_smul (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (ε : ℝ) (x : Vec n) :
    ∫ y : Vec n, (maxwellian y * (a x + ε * kineticCorrector b a Da (x, y))) • (b x + y) =
      a x • correctedDrift b ε x - ε • Da x := by
  have hM : Integrable (maxwellian : Vec n → ℝ) := by
    simpa using integrable_one_add_norm_pow_mul_maxwellian (n := n) 0
  have hρ : Integrable fun y => maxwellian y * (a x + ε * kineticCorrector b a Da (x, y)) := by
    convert (hM.const_mul (a x)).fun_add
      ((integrable_maxwellian_mul_kineticCorrector b a Da x).const_mul ε) using 1
    funext y
    ring
  have e : (fun y : Vec n =>
      (maxwellian y * (a x + ε * kineticCorrector b a Da (x, y))) • (b x + y)) =
      fun y => (maxwellian y * (a x + ε * kineticCorrector b a Da (x, y))) • b x +
        (a x • (maxwellian y • y) + ε • ((maxwellian y * kineticCorrector b a Da (x, y)) • y)) := by
    funext y
    module
  have h₁ := (integrable_maxwellian_smul_id (n := n)).fun_smul (a x)
  have h₂ := (integrable_maxwellian_mul_kineticCorrector_smul b a Da x).fun_smul ε
  have hF : correctedDrift b ε x = b x - ε • acceleration b x := rfl
  rw [e, integral_add (hρ.smul_const _) (h₁.fun_add h₂), integral_add h₁ h₂, integral_smul_const,
    integral_smul, integral_smul, integral_maxwellian_mul_profile, integral_maxwellian_smul_id,
    integral_maxwellian_mul_kineticCorrector_smul, hF]
  module

end StationaryKFP
