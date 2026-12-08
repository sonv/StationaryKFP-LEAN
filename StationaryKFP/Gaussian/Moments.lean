/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Gaussian.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Moments of the standard Gaussian

The moments of the standard Gaussian `M(y) = (2π)^{-n/2} e^{-|y|²/2}` (`maxwellian`) on `ℝⁿ`
that §3 of `main-ndim-projection.tex` (commit `1f1676f`) uses: the moment identities of graph node
`ext:gaussian-moments` (statement source l.1360–1366).

- The odd moments vanish: `∫ y^γ M dy = 0` for every multi-index `γ` of odd order (l.1360–1362),
  and more generally `∫ F M dy = 0` for every odd function `F`. Both statements are proved here
  (`integral_prod_pow_mul_maxwellian_of_odd`, `integral_mul_maxwellian_of_odd`), but they are
  private; the exported odd moments are those of orders one and three that §3 uses,
  `∫ yᵢ M dy = 0` and `∫ yᵢ yⱼ yₖ M dy = 0`.
- The second moments are `∫ yᵢ yⱼ M dy = δᵢⱼ` (l.1360; stated at l.1466).
- The fourth-moment identity `∫ yᵢ yⱼ (yₖ yₗ − δₖₗ) M dy = δᵢₖ δⱼₗ + δᵢₗ δⱼₖ` (l.1366). The proof
  of `lem:corrector-coercivity` uses it again (l.1468–1481) with `yᵢ yⱼ` replaced by
  `yᵢ yⱼ − δᵢⱼ`, which changes nothing because `∫ (yₖ yₗ − δₖₗ) M dy = 0`.

The node's facts `∫ M dy = 1` and the finiteness of all polynomial moments are
`integral_maxwellian` and `integrable_one_add_norm_pow_mul_maxwellian` in
`StationaryKFP.Gaussian.Basic`.

The odd moments follow from the symmetry `M(−y) = M(y)`, which needs no integrability, since the
Bochner integral is invariant under `y ↦ −y` for every integrand. The even ones follow from the
Gaussian integration by parts `∫ yᵢ F M dy = ∫ (∂ᵢF) M dy`, which holds because `∂ᵢM = −yᵢ M`.

The private polynomial-growth API and the private moment lemmas below are shared with
`StationaryKFP.Approximation.CorrectorMoments`, which imports this module with `import all`.
-/

public section

open MeasureTheory Filter

namespace StationaryKFP

variable {n : ℕ}

/-! ### Functions of polynomial growth -/

/-- `F` is continuous and grows at most polynomially, so that `F M` is integrable. -/
private def PolyGrowth (F : Vec n → ℝ) : Prop :=
  Continuous F ∧ ∃ (m : ℕ) (C : ℝ), ∀ y, |F y| ≤ C * (1 + ‖y‖) ^ m

private theorem PolyGrowth.const (c : ℝ) : PolyGrowth fun _ : Vec n => c :=
  ⟨continuous_const, 0, |c|, fun _ => by simp⟩

private theorem PolyGrowth.coord (i : Fin n) : PolyGrowth fun y : Vec n => y i := by
  refine ⟨by fun_prop, 1, 1, fun y => ?_⟩
  have h : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  simp only [pow_one, one_mul]
  linarith

private theorem PolyGrowth.mul {F G : Vec n → ℝ} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth fun y => F y * G y := by
  obtain ⟨hFc, m, C, hC⟩ := hF
  obtain ⟨hGc, m', C', hC'⟩ := hG
  refine ⟨hFc.mul hGc, m + m', C * C', fun y => ?_⟩
  calc |F y * G y| = |F y| * |G y| := abs_mul _ _
    _ ≤ (C * (1 + ‖y‖) ^ m) * (C' * (1 + ‖y‖) ^ m') :=
        mul_le_mul (hC y) (hC' y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
    _ = C * C' * (1 + ‖y‖) ^ (m + m') := by ring

private theorem PolyGrowth.sub {F G : Vec n → ℝ} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth fun y => F y - G y := by
  obtain ⟨hFc, m, C, hC⟩ := hF
  obtain ⟨hGc, m', C', hC'⟩ := hG
  refine ⟨hFc.sub hGc, m + m', C + C', fun y => ?_⟩
  have hr : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have h0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have h0' : 0 ≤ C' := by simpa using (abs_nonneg _).trans (hC' 0)
  calc |F y - G y| ≤ |F y| + |G y| := abs_sub _ _
    _ ≤ C * (1 + ‖y‖) ^ m + C' * (1 + ‖y‖) ^ m' := add_le_add (hC y) (hC' y)
    _ ≤ C * (1 + ‖y‖) ^ (m + m') + C' * (1 + ‖y‖) ^ (m + m') := by
        gcongr <;> first | exact hr | omega
    _ = (C + C') * (1 + ‖y‖) ^ (m + m') := by ring

private theorem PolyGrowth.hermite (k l : Fin n) :
    PolyGrowth fun y : Vec n => hermiteQuadratic y k l :=
  ((coord k).mul (coord l)).sub (const _)

private theorem PolyGrowth.integrable {F : Vec n → ℝ} (hF : PolyGrowth F) :
    Integrable fun y => F y * maxwellian y := by
  obtain ⟨hFc, m, C, hC⟩ := hF
  refine ((integrable_one_add_norm_pow_mul_maxwellian m).const_mul C).mono'
    (hFc.mul contDiff_maxwellian.continuous).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (maxwellian_pos y).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC y) (maxwellian_pos y).le

/-! ### Symmetry and integration by parts -/

private theorem maxwellian_neg (y : Vec n) : maxwellian (-y) = maxwellian y := by
  simp only [maxwellian, norm_neg]

/-- The integral of an odd function against the standard Gaussian vanishes, by the symmetry
`M(−y) = M(y)`. No integrability is needed: `∫ f(−y) dy = ∫ f(y) dy` holds for every integrand. -/
theorem integral_mul_maxwellian_of_odd {F : Vec n → ℝ} (hF : F.Odd) :
    ∫ y, F y * maxwellian y = 0 := by
  have h := integral_neg_eq_self (fun y : Vec n => F y * maxwellian y) volume
  simp only [hF.eq, maxwellian_neg, neg_mul, integral_neg] at h
  linarith

/-- Gaussian integration by parts in the direction `eᵢ`: `∫ yᵢ F M dy = ∫ (∂ᵢF) M dy`, because
`∂ᵢM = −yᵢ M`. -/
private theorem integral_coord_mul_mul_maxwellian_eq {F : Vec n → ℝ}
    {F' : Vec n → Vec n →L[ℝ] ℝ} (hF : ∀ y, HasFDerivAt F (F' y) y) (i : Fin n)
    (h₁ : Integrable fun y => F' y (EuclideanSpace.single i 1) * maxwellian y)
    (h₂ : Integrable fun y => y i * F y * maxwellian y)
    (h₃ : Integrable fun y => F y * maxwellian y) :
    ∫ y, y i * F y * maxwellian y = ∫ y, F' y (EuclideanSpace.single i 1) * maxwellian y := by
  have hM (y : Vec n) :
      fderiv ℝ maxwellian y (EuclideanSpace.single i 1) = -(y i * maxwellian y) := by
    rw [(hasFDerivAt_maxwellian y).fderiv]
    simp [EuclideanSpace.inner_single_right, mul_comm]
  have e : (fun y => F y * fderiv ℝ maxwellian y (EuclideanSpace.single i 1)) =
      fun y => -(y i * F y * maxwellian y) := by
    funext y
    rw [hM]
    ring
  have e' : (fun y => fderiv ℝ F y (EuclideanSpace.single i 1) * maxwellian y) =
      fun y => F' y (EuclideanSpace.single i 1) * maxwellian y := by
    funext y
    rw [(hF y).fderiv]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := F) (g := maxwellian) (v := EuclideanSpace.single i 1)
    (by rw [e']; exact h₁) (by rw [e]; exact h₂.fun_neg) h₃
    (fun y _ => (hF y).differentiableAt)
    (fun y _ => (hasFDerivAt_maxwellian y).differentiableAt)
  rw [e, e', integral_neg, neg_inj] at key
  exact key

private theorem hasFDerivAt_coord (m : Fin n) (y : Vec n) :
    HasFDerivAt (fun y : Vec n => y m) (EuclideanSpace.proj m : Vec n →L[ℝ] ℝ) y :=
  (EuclideanSpace.proj m : Vec n →L[ℝ] ℝ).hasFDerivAt

private theorem ite_one_mul_ite_one (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ℝ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! ### The moments -/

/-- The odd-moment clause of graph node `ext:gaussian-moments` (l.1360–1366): `∫ y^γ M dy = 0`
for every multi-index `γ` of odd order `|γ| = γ₁ + ⋯ + γₙ`, where `y^γ = y₁^γ₁ ⋯ yₙ^γₙ`. -/
theorem integral_prod_pow_mul_maxwellian_of_odd (γ : Fin n → ℕ) (hγ : Odd (∑ i, γ i)) :
    ∫ y : Vec n, (∏ i, y i ^ γ i) * maxwellian y = 0 :=
  integral_mul_maxwellian_of_odd fun y => by
    simp only [PiLp.neg_apply]
    rw [Finset.prod_congr rfl fun i _ => neg_pow (y i) (γ i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hγ.neg_one_pow, neg_one_mul]

/-- The first moments of the standard Gaussian vanish, `∫ yᵢ M dy = 0`: the odd moments of order
one of graph node `ext:gaussian-moments` (l.1360–1366; used at l.1360). -/
theorem integral_coord_mul_maxwellian (i : Fin n) : ∫ y : Vec n, y i * maxwellian y = 0 :=
  integral_mul_maxwellian_of_odd fun y => by simp only [PiLp.neg_apply]

/-- The second moments of the standard Gaussian, `∫ yᵢ yⱼ M dy = δᵢⱼ`, of graph node
`ext:gaussian-moments` (l.1360–1366; stated at l.1466). -/
theorem integral_coord_mul_coord_mul_maxwellian (i j : Fin n) :
    ∫ y : Vec n, y i * y j * maxwellian y = if i = j then 1 else 0 := by
  rw [integral_coord_mul_mul_maxwellian_eq (hasFDerivAt_coord j) i (PolyGrowth.const _).integrable
    ((PolyGrowth.coord i).mul (.coord j)).integrable (PolyGrowth.coord j).integrable,
    integral_const_mul, integral_maxwellian, mul_one]
  simp only [PiLp.proj_apply, PiLp.single_apply, @eq_comm _ j i]

/-- The third moments of the standard Gaussian vanish, `∫ yᵢ yⱼ yₖ M dy = 0`: the odd moments of
order three of graph node `ext:gaussian-moments` (l.1360–1366; used at l.1361–1362). -/
theorem integral_coord_mul_coord_mul_coord_mul_maxwellian (i j k : Fin n) :
    ∫ y : Vec n, y i * y j * y k * maxwellian y = 0 :=
  integral_mul_maxwellian_of_odd fun y => by simp only [PiLp.neg_apply, mul_neg, neg_mul, neg_neg]

/-- The Hermite quadratic `yₖ yₗ − δₖₗ` has zero Gaussian average. -/
private theorem integral_hermiteQuadratic_mul_maxwellian (k l : Fin n) :
    ∫ y : Vec n, hermiteQuadratic y k l * maxwellian y = 0 := by
  simp only [hermiteQuadratic, sub_mul]
  rw [integral_sub ((PolyGrowth.coord k).mul (.coord l)).integrable
    (PolyGrowth.const _).integrable, integral_const_mul, integral_maxwellian,
    integral_coord_mul_coord_mul_maxwellian, mul_one, sub_self]

/-- The odd moments `∫ yₘ (yₖ yₗ − δₖₗ) M dy = 0`. -/
private theorem integral_coord_mul_hermiteQuadratic_mul_maxwellian (m k l : Fin n) :
    ∫ y : Vec n, y m * hermiteQuadratic y k l * maxwellian y = 0 :=
  integral_mul_maxwellian_of_odd fun y => by
    simp only [hermiteQuadratic, PiLp.neg_apply, mul_neg, neg_mul, neg_neg]

/-- The Gaussian fourth-moment identity `∫ yᵢ yⱼ (yₖ yₗ − δₖₗ) M dy = δᵢₖ δⱼₗ + δᵢₗ δⱼₖ` of graph
node `ext:gaussian-moments` (l.1366; used again at l.1468–1481). -/
theorem integral_coord_mul_coord_mul_hermiteQuadratic_mul_maxwellian (i j k l : Fin n) :
    ∫ y : Vec n, y i * y j * hermiteQuadratic y k l * maxwellian y =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  set D : Vec n → Vec n →L[ℝ] ℝ := fun y =>
    y j • (y k • (EuclideanSpace.proj l : Vec n →L[ℝ] ℝ) + y l • EuclideanSpace.proj k) +
      hermiteQuadratic y k l • EuclideanSpace.proj j with hD_def
  have hF (y : Vec n) : HasFDerivAt (fun y : Vec n => y j * hermiteQuadratic y k l) (D y) y :=
    (hasFDerivAt_coord j y).fun_mul
      (((hasFDerivAt_coord k y).fun_mul (hasFDerivAt_coord l y)).sub_const _)
  have hD : (fun y => D y (EuclideanSpace.single i 1) * maxwellian y) = fun y =>
      (if l = i then 1 else 0) * (y j * y k * maxwellian y) +
        (if k = i then 1 else 0) * (y j * y l * maxwellian y) +
        (if j = i then 1 else 0) * (hermiteQuadratic y k l * maxwellian y) := by
    funext y
    simp only [hD_def, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply]
    ring
  have I₁ := ((PolyGrowth.coord j).mul (.coord k)).integrable
  have I₂ := ((PolyGrowth.coord j).mul (.coord l)).integrable
  have I₃ := (PolyGrowth.hermite k l).integrable
  have h := integral_coord_mul_mul_maxwellian_eq hF i
    (by rw [hD]; exact ((I₁.const_mul _).fun_add (I₂.const_mul _)).fun_add (I₃.const_mul _))
    ((PolyGrowth.coord i).mul ((PolyGrowth.coord j).mul (.hermite k l))).integrable
    ((PolyGrowth.coord j).mul (.hermite k l)).integrable
  rw [hD, integral_add ((I₁.const_mul _).fun_add (I₂.const_mul _)) (I₃.const_mul _),
    integral_add (I₁.const_mul _) (I₂.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_coord_mul_coord_mul_maxwellian,
    integral_coord_mul_coord_mul_maxwellian, integral_hermiteQuadratic_mul_maxwellian,
    mul_zero, add_zero, ite_one_mul_ite_one, ite_one_mul_ite_one] at h
  have e : (fun y : Vec n => y i * y j * hermiteQuadratic y k l * maxwellian y) =
      fun y => y i * (y j * hermiteQuadratic y k l) * maxwellian y := by
    funext y
    ring
  rw [e, h, add_comm]
  simp only [@eq_comm _ l i, @eq_comm _ k i]

end StationaryKFP
