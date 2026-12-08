/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Gaussian.Basic
import all StationaryKFP.Gaussian.Moments  -- for its private integrability and moment lemmas
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The norm identity for the kinetic corrector

The exact `𝓗`-norm of the kinetic corrector `g[a] = −y·(∇ₓa + c a) − ½ a (y⊗y − Id) : S`
(`kineticCorrector`): graph node `lem:corrector-coercivity#norm-identity` of
`main-ndim-projection.tex` (commit `1f1676f`), the identity `eq:corrector-norm` of
`lem:corrector-coercivity` (statement l.1441–1447, proof l.1453–1488). For `a ∈ H¹(𝕋ⁿ)` with weak
gradient `Da`,
`‖g[a]‖²_𝓗 = ‖∇ₓa + c a‖²_{L²} + ½ ‖a S‖²_{L²}`,
where `𝓗 = L²(M(y) dx dy)` (`gaussianPhaseMeasure`) and `|a S|² = ∑ᵢⱼ (a Sᵢⱼ)²` is the Frobenius
norm.

At each fixed `x`, `g[a](x, ·)` is the polynomial `Q(y) = ∑ₗ uₗ yₗ + ∑ᵢⱼ Dᵢⱼ (yᵢ yⱼ − δᵢⱼ)` with
`u = −(∇ₓa + c a)` and `D = −½ a S`. The Gaussian moments of `StationaryKFP.Gaussian.Moments`
(graph node `ext:gaussian-moments`) give `∫ yₗ Q M dy = uₗ`, from `∫ yᵢ yⱼ M dy = δᵢⱼ` (l.1466)
and the vanishing of the odd moments, which makes the terms of Hermite degree one and two
orthogonal (l.1454–1457), and `∫ (yₖ yₗ − δₖₗ) Q M dy = Dₖₗ + Dₗₖ`, from the fourth-moment identity
(l.1468–1481). Hence `∫ Q² M dy = |u|² + ∑ᵢⱼ Dᵢⱼ (Dᵢⱼ + Dⱼᵢ) = |∇ₓa + c a|² + ½ ∑ᵢⱼ (a Sᵢⱼ)²`,
because `S` is symmetric. The source writes the quadratic term with `A = D_x b`
(`eq:corrector-formula`) and uses `|A|² + A : Aᵀ = 2|S|²`; `kineticCorrector` is defined with `S`
(`eq:intro-corrector`), so the same computation gives `S : S + S : Sᵀ = 2|S|²` directly.
Integrating over the cell (Fubini on `𝕋ⁿ × ℝⁿ`) proves `eq:corrector-norm`.

The integrability that the source leaves implicit holds because `a` and `Da` are square
integrable on the cell, and `c` and `S` are bounded, being continuous and `ℤⁿ`-periodic (as the
source notes at l.1489–1490). The identity uses only the pointwise algebra of `g[a]`, not the
weak-gradient property of `Da`. The private integrability API and moment lemmas of
`StationaryKFP.Gaussian.Moments` are used through `import all`, as in
`StationaryKFP.Approximation.CorrectorMoments`.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Polynomials of Hermite degree at most two -/

/-- The polynomial `Q(y) = ∑ₗ uₗ yₗ + ∑ᵢⱼ Dᵢⱼ (yᵢ yⱼ − δᵢⱼ)` of Hermite degree at most two. -/
private def hermitePoly (u : Vec n) (D : Fin n → Fin n → ℝ) (y : Vec n) : ℝ :=
  ∑ l, u l * y l + ∑ i, ∑ j, D i j * hermiteQuadratic y i j

/-- The integrand `P Q M`, expanded in the moments of `M`. -/
private theorem mul_hermitePoly_mul_maxwellian_eq (u : Vec n) (D : Fin n → Fin n → ℝ)
    (P : Vec n → ℝ) (y : Vec n) :
    P y * hermitePoly u D y * maxwellian y =
      ∑ l, u l * (P y * y l * maxwellian y) +
        ∑ i, ∑ j, D i j * (P y * hermiteQuadratic y i j * maxwellian y) := by
  rw [hermitePoly, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem integrable_mul_hermitePoly_mul_maxwellian (u : Vec n) (D : Fin n → Fin n → ℝ)
    {P : Vec n → ℝ} (hP : PolyGrowth P) :
    Integrable fun y => P y * hermitePoly u D y * maxwellian y := by
  simp_rw [mul_hermitePoly_mul_maxwellian_eq u D P]
  exact (integrable_finsetSum _ fun l _ => (hP.mul (.coord l)).integrable.const_mul _).fun_add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hP.mul (.hermite i j)).integrable.const_mul _)

/-- The moment of `Q` against a weight `P` of polynomial growth, in terms of the moments of `M`
against `P yₗ` and `P (yᵢ yⱼ − δᵢⱼ)`. -/
private theorem integral_mul_hermitePoly_mul_maxwellian (u : Vec n) (D : Fin n → Fin n → ℝ)
    {P : Vec n → ℝ} (hP : PolyGrowth P) :
    ∫ y, P y * hermitePoly u D y * maxwellian y =
      ∑ l, u l * (∫ y, P y * y l * maxwellian y) +
        ∑ i, ∑ j, D i j * ∫ y, P y * hermiteQuadratic y i j * maxwellian y := by
  simp_rw [mul_hermitePoly_mul_maxwellian_eq u D P]
  rw [integral_add
    (integrable_finsetSum _ fun l _ => (hP.mul (.coord l)).integrable.const_mul _)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hP.mul (.hermite i j)).integrable.const_mul _),
    integral_finsetSum _ fun l _ => (hP.mul (.coord l)).integrable.const_mul _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hP.mul (.hermite i j)).integrable.const_mul _]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hP.mul (.hermite i j)).integrable.const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The odd moments `∫ (yₖ yₗ − δₖₗ) yₘ M dy = 0`. -/
private theorem integral_hermiteQuadratic_mul_coord_mul_maxwellian (k l m : Fin n) :
    ∫ y : Vec n, hermiteQuadratic y k l * y m * maxwellian y = 0 :=
  integral_mul_maxwellian_of_odd fun y => by
    simp only [hermiteQuadratic, PiLp.neg_apply, mul_neg, neg_mul, neg_neg]

/-- The fourth-moment identity `∫ (yᵢ yⱼ − δᵢⱼ) (yₖ yₗ − δₖₗ) M dy = δᵢₖ δⱼₗ + δᵢₗ δⱼₖ`
(l.1468–1481), from `∫ yᵢ yⱼ (yₖ yₗ − δₖₗ) M dy = δᵢₖ δⱼₗ + δᵢₗ δⱼₖ` and
`∫ (yₖ yₗ − δₖₗ) M dy = 0`. -/
private theorem integral_hermiteQuadratic_mul_hermiteQuadratic_mul_maxwellian (i j k l : Fin n) :
    ∫ y : Vec n, hermiteQuadratic y i j * hermiteQuadratic y k l * maxwellian y =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  have e : (fun y : Vec n => hermiteQuadratic y i j * hermiteQuadratic y k l * maxwellian y) =
      fun y => y i * y j * hermiteQuadratic y k l * maxwellian y -
        (if i = j then 1 else 0) * (hermiteQuadratic y k l * maxwellian y) := by
    funext y
    have h : hermiteQuadratic y i j = y i * y j - if i = j then 1 else 0 := rfl
    rw [h]
    ring
  rw [e, integral_sub (((PolyGrowth.coord i).mul (.coord j)).mul (.hermite k l)).integrable
    ((PolyGrowth.hermite k l).integrable.const_mul _), integral_const_mul,
    integral_coord_mul_coord_mul_hermiteQuadratic_mul_maxwellian,
    integral_hermiteQuadratic_mul_maxwellian, mul_zero, sub_zero]

/-- `∫ yₗ Q M dy = uₗ`. -/
private theorem integral_coord_mul_hermitePoly_mul_maxwellian (u : Vec n)
    (D : Fin n → Fin n → ℝ) (l : Fin n) :
    ∫ y, y l * hermitePoly u D y * maxwellian y = u l := by
  rw [integral_mul_hermitePoly_mul_maxwellian u D (PolyGrowth.coord l)]
  simp only [integral_coord_mul_coord_mul_maxwellian,
    integral_coord_mul_hermiteQuadratic_mul_maxwellian, mul_zero, Finset.sum_const_zero,
    add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `∫ (yₖ yₗ − δₖₗ) Q M dy = Dₖₗ + Dₗₖ`. -/
private theorem integral_hermiteQuadratic_mul_hermitePoly_mul_maxwellian (u : Vec n)
    (D : Fin n → Fin n → ℝ) (k l : Fin n) :
    ∫ y, hermiteQuadratic y k l * hermitePoly u D y * maxwellian y = D k l + D l k := by
  rw [integral_mul_hermitePoly_mul_maxwellian u D (PolyGrowth.hermite k l)]
  simp only [integral_hermiteQuadratic_mul_coord_mul_maxwellian,
    integral_hermiteQuadratic_mul_hermiteQuadratic_mul_maxwellian, mul_zero,
    Finset.sum_const_zero, zero_add, ite_and, mul_add, mul_ite, mul_one,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The integrand `Q² M`, linear in the moments `yₗ Q M` and `(yᵢ yⱼ − δᵢⱼ) Q M`. -/
private theorem hermitePoly_sq_mul_maxwellian_eq (u : Vec n) (D : Fin n → Fin n → ℝ)
    (y : Vec n) :
    hermitePoly u D y ^ 2 * maxwellian y =
      ∑ l, u l * (y l * hermitePoly u D y * maxwellian y) +
        ∑ i, ∑ j, D i j * (hermiteQuadratic y i j * hermitePoly u D y * maxwellian y) := by
  rw [sq, mul_hermitePoly_mul_maxwellian_eq u D (hermitePoly u D) y]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem integrable_hermitePoly_sq_mul_maxwellian (u : Vec n)
    (D : Fin n → Fin n → ℝ) :
    Integrable fun y => hermitePoly u D y ^ 2 * maxwellian y := by
  simp_rw [hermitePoly_sq_mul_maxwellian_eq u D]
  exact (integrable_finsetSum _ fun l _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.coord l)).const_mul _).fun_add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.hermite i j)).const_mul _)

/-- `∫ Q² M dy = |u|² + ∑ᵢⱼ Dᵢⱼ (Dᵢⱼ + Dⱼᵢ)`. -/
private theorem integral_hermitePoly_sq_mul_maxwellian (u : Vec n) (D : Fin n → Fin n → ℝ) :
    ∫ y, hermitePoly u D y ^ 2 * maxwellian y =
      ∑ l, u l * u l + ∑ i, ∑ j, D i j * (D i j + D j i) := by
  simp_rw [hermitePoly_sq_mul_maxwellian_eq u D]
  rw [integral_add
    (integrable_finsetSum _ fun l _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.coord l)).const_mul _)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.hermite i j)).const_mul _),
    integral_finsetSum _ fun l _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.coord l)).const_mul _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.hermite i j)).const_mul _]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, integral_coord_mul_hermitePoly_mul_maxwellian]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ =>
      (integrable_mul_hermitePoly_mul_maxwellian u D (.hermite i j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_hermiteQuadratic_mul_hermitePoly_mul_maxwellian]

/-! ### The corrector at a fixed position -/

private theorem strainRate_comm (b : Vec n → Vec n) (x : Vec n) (i j : Fin n) :
    strainRate b x j i = strainRate b x i j := by
  simp only [strainRate, add_comm]

/-- At fixed `x`, `g[a](x, ·)` is the polynomial `Q` with `u = −(∇ₓa + c a)` and `D = −½ a S`. -/
private theorem kineticCorrector_eq_hermitePoly (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (x y : Vec n) :
    kineticCorrector b a Da (x, y) =
      hermitePoly (-(Da x + a x • acceleration b x))
        (fun i j => -(1 / 2) * a x * strainRate b x i j) y := by
  simp only [kineticCorrector, hermitePoly, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.neg_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem integrable_kineticCorrector_sq_mul_maxwellian (b : Vec n → Vec n)
    (a : Vec n → ℝ) (Da : Vec n → Vec n) (x : Vec n) :
    Integrable fun y => kineticCorrector b a Da (x, y) ^ 2 * maxwellian y := by
  simp_rw [kineticCorrector_eq_hermitePoly]
  exact integrable_hermitePoly_sq_mul_maxwellian _ _

/-- The norm identity at a fixed position (l.1457–1487):
`∫ g[a](x, y)² M(y) dy = |∇ₓa + c a|² + ½ ∑ᵢⱼ (a Sᵢⱼ)²` for every `x`. -/
private theorem integral_kineticCorrector_sq_mul_maxwellian (b : Vec n → Vec n)
    (a : Vec n → ℝ) (Da : Vec n → Vec n) (x : Vec n) :
    ∫ y, kineticCorrector b a Da (x, y) ^ 2 * maxwellian y =
      ‖Da x + a x • acceleration b x‖ ^ 2
        + (1 / 2) * ∑ i, ∑ j, (a x * strainRate b x i j) ^ 2 := by
  simp_rw [kineticCorrector_eq_hermitePoly]
  rw [integral_hermitePoly_sq_mul_maxwellian, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  simp only [PiLp.neg_apply, strainRate_comm b x, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Boundedness of `c` and `S` -/

/-- A continuous `ℤⁿ`-periodic function is bounded: it takes all its values on the compact closed
unit cube. -/
private theorem exists_forall_norm_le_of_isPeriodic {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : Continuous f) (hper : IsPeriodic f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  have hK : IsCompact
      ((PiLp.homeomorph 2 fun _ : Fin n => ℝ) ⁻¹' Set.pi univ fun _ => Icc (0 : ℝ) 1) :=
    (PiLp.homeomorph 2 _).isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun x => ?_⟩
  have hx := hper (fun i => ⌊x i⌋) (x - latticeVec fun i => ⌊x i⌋)
  rw [sub_add_cancel] at hx
  rw [hx]
  refine hC _ fun i _ => ?_
  show (x - latticeVec fun i => ⌊x i⌋) i ∈ Icc (0 : ℝ) 1
  rw [PiLp.sub_apply, latticeVec, PiLp.toLp_apply, Int.self_sub_floor]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The derivative of a `ℤⁿ`-periodic function is `ℤⁿ`-periodic. -/
private theorem fderiv_add_latticeVec {b : Vec n → Vec n} (hb_per : IsPeriodic b)
    (z : Fin n → ℤ) (x : Vec n) : fderiv ℝ b (x + latticeVec z) = fderiv ℝ b x := by
  rw [← fderiv_comp_add_right, show (fun y => b (y + latticeVec z)) = b from funext (hb_per z)]

private theorem continuous_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    Continuous (acceleration b) :=
  (hb.continuous_fderiv (by simp)).clm_apply hb.continuous

private theorem continuous_strainRate {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    Continuous fun x => strainRate b x i j := by
  have hJ (i j : Fin n) : Continuous fun x => jacobianEntry b x i j :=
    (PiLp.continuous_apply 2 _ i).comp
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ((hJ i j).add (hJ j i)).div_const 2

/-- The acceleration `c = (D_x b) b` is bounded. -/
private theorem exists_forall_norm_acceleration_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : ∃ C, ∀ x, ‖acceleration b x‖ ≤ C :=
  exists_forall_norm_le_of_isPeriodic (continuous_acceleration hb) fun z x => by
    simp only [acceleration, fderiv_add_latticeVec hb_per, hb_per z x]

/-- The entries of the strain-rate tensor `S` are bounded. -/
private theorem exists_forall_norm_strainRate_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (i j : Fin n) : ∃ C, ∀ x, ‖strainRate b x i j‖ ≤ C :=
  exists_forall_norm_le_of_isPeriodic (continuous_strainRate hb i j) fun z x => by
    simp only [strainRate, jacobianEntry, fderiv_add_latticeVec hb_per]

/-! ### Integration over the cell -/

private theorem phaseVolume_eq_torusVolume_prod :
    (phaseVolume : Measure (Vec n × Vec n)) = torusVolume.prod volume := by
  rw [phaseVolume, torusVolume, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- **The norm identity for the kinetic corrector** (graph node
`lem:corrector-coercivity#norm-identity`, the identity `eq:corrector-norm` of
`lem:corrector-coercivity` in `main-ndim-projection.tex`, statement l.1441–1447, proof
l.1453–1488): for `a ∈ H¹(𝕋ⁿ)` with weak gradient `Da`,
`‖g[a]‖²_𝓗 = ‖∇ₓa + c a‖²_{L²} + ½ ‖a S‖²_{L²}`, where `|a S|² = ∑ᵢⱼ (a Sᵢⱼ)²` is the Frobenius
norm. -/
theorem integral_kineticCorrector_sq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} {Da : Vec n → Vec n}
    (ha : IsPeriodicH1With a Da) :
    ∫ p, kineticCorrector b a Da p ^ 2 ∂gaussianPhaseMeasure =
      ∫ x, ‖Da x + a x • acceleration b x‖ ^ 2 ∂torusVolume
        + (1 / 2) * ∫ x, ∑ i, ∑ j, (a x * strainRate b x i j) ^ 2 ∂torusVolume := by
  obtain ⟨-, -, ha2, hDa2, -⟩ := ha
  have hc := continuous_acceleration hb
  obtain ⟨Cc, hCc⟩ := exists_forall_norm_acceleration_le hb hb_per
  -- `∇ₓa + c a` and the entries of `a S` are square integrable on the cell.
  have hw : MemLp (fun x => Da x + a x • acceleration b x) 2 torusVolume := by
    refine hDa2.add (ha2.of_le_mul (c := Cc)
      (ha2.aestronglyMeasurable.smul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_))
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCc x) (norm_nonneg _)
  have haS (i j : Fin n) : MemLp (fun x => a x * strainRate b x i j) 2 torusVolume := by
    obtain ⟨C, hC⟩ := exists_forall_norm_strainRate_le hb hb_per i j
    refine ha2.of_le_mul (c := C)
      (ha2.aestronglyMeasurable.mul (continuous_strainRate hb i j).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hw2 := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have hS2 : Integrable (fun x => ∑ i, ∑ j, (a x * strainRate b x i j) ^ 2) torusVolume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (haS i j).integrable_sq
  -- The integrand `g[a]² M` on the product `𝕋ⁿ × ℝⁿ`.
  have hmeas : AEStronglyMeasurable
      (fun p : Vec n × Vec n => maxwellian p.2 * kineticCorrector b a Da p ^ 2)
      (torusVolume.prod volume) := by
    have hW : AEStronglyMeasurable
        (fun p : Vec n × Vec n => Da p.1 + a p.1 • acceleration b p.1)
        (torusVolume.prod volume) := hw.aestronglyMeasurable.comp_fst
    have hH : Continuous fun p : Vec n × Vec n =>
        ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)).sub continuous_const).mul
        ((continuous_strainRate hb i j).comp continuous_fst)
    have hg : AEStronglyMeasurable (kineticCorrector b a Da) (torusVolume.prod volume) :=
      (continuous_snd.aestronglyMeasurable.inner hW).neg.sub
        ((ha2.aestronglyMeasurable.comp_fst.const_mul (1 / 2)).mul hH.aestronglyMeasurable)
    exact (contDiff_maxwellian.continuous.comp continuous_snd).aestronglyMeasurable.mul
      (hg.pow 2)
  have hinner (x : Vec n) : ∫ y, maxwellian y * kineticCorrector b a Da (x, y) ^ 2 =
      ‖Da x + a x • acceleration b x‖ ^ 2
        + (1 / 2) * ∑ i, ∑ j, (a x * strainRate b x i j) ^ 2 := by
    simp_rw [mul_comm (maxwellian _)]
    exact integral_kineticCorrector_sq_mul_maxwellian b a Da x
  have hint : Integrable
      (fun p : Vec n × Vec n => maxwellian p.2 * kineticCorrector b a Da p ^ 2)
      (torusVolume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · simpa only [mul_comm (maxwellian _)] using
        integrable_kineticCorrector_sq_mul_maxwellian b a Da x
    · refine (hw2.add (hS2.const_mul (1 / 2))).congr (Eventually.of_forall fun x => ?_)
      rw [Pi.add_apply, ← hinner x]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (maxwellian_pos y).le (sq_nonneg _))).symm
  -- Fubini on `𝕋ⁿ × ℝⁿ`, then the norm identity at each fixed position.
  have hdens : Measurable fun p : Vec n × Vec n => ENNReal.ofReal (maxwellian p.2) :=
    (contDiff_maxwellian.continuous.measurable.comp measurable_snd).ennreal_ofReal
  have e : (fun p : Vec n × Vec n =>
      (ENNReal.ofReal (maxwellian p.2)).toReal • kineticCorrector b a Da p ^ 2) =
        fun p => maxwellian p.2 * kineticCorrector b a Da p ^ 2 := by
    funext p
    rw [ENNReal.toReal_ofReal (maxwellian_pos p.2).le, smul_eq_mul]
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), phaseVolume_eq_torusVolume_prod, e,
    integral_prod _ hint]
  simp only [hinner]
  rw [integral_add hw2 (hS2.const_mul _), integral_const_mul]

end StationaryKFP
