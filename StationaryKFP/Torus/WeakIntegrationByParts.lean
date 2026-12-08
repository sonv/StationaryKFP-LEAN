/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integration by parts against periodic `H¹` functions

For a smooth `ℤⁿ`-periodic vector field `ψ` and `φ ∈ H¹(𝕋ⁿ)` with weak gradient `Dφ`,
`∫_{𝕋ⁿ} ψ·Dφ dx = −∫_{𝕋ⁿ} (∇·ψ) φ dx`. This is the integration by parts on `𝕋ⁿ` between smooth
periodic fields and `H¹(𝕋ⁿ)` functions behind the weak operators of `eq:weak-operators` and the
weak form of graph node `eq:stationary-u` of `main-ndim-projection.tex` (commit `1f1676f`),
l.648–672 (the `H¹` conventions and `eq:weak-operators`) and l.1064–1072 (`eq:stationary-u`).

`HasWeakGradient` is an identity on `ℝⁿ` against compactly supported test functions, while the
target is an identity on the unit cell. The proof builds a smooth compactly supported cutoff `χ`
whose lattice translates sum to one, `∑_{z ∈ ℤⁿ} χ(x + z) = 1`, tests the weak gradient against the
components of `χ ψ`, and folds the integrals over `ℝⁿ` back onto the cell with the fundamental
domain `[0,1)ⁿ` of `ℤⁿ` (`ZSpan.isAddFundamentalDomain`). The lattice, the cell and the
unfolding lemmas are in `StationaryKFP.Torus.Lattice`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Pointwise RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The cutoff box -/

/-- The box of lattice vectors used for the cutoff. -/
private noncomputable def box₀ : Finset (Fin n → ℤ) := box ⌈((n : ℝ) + 2) + ((n : ℝ) + 2)⌉₊

private theorem mem_box₀ {y : Vec n} {z : Fin n → ℤ} (hy : ‖y‖ ≤ n + 2)
    (hyz : ‖y + latticeVec z‖ ≤ n + 2) : z ∈ box₀ :=
  mem_box_of_norm_le hy hyz

/-- **Unfolding onto the cell.** For `g` continuous with compact support whose translates by
`z ∉ box₀` vanish on the cell, and `F` periodic and integrable on the cell,
`∫_{ℝⁿ} g F = ∫_{[0,1)ⁿ} (∑_{z ∈ box₀} g(· + z)) F`. -/
private theorem integral_mul_eq_setIntegral_cell {g F : Vec n → ℝ} (hg : Continuous g)
    (hg_supp : HasCompactSupport g)
    (hg_zero : ∀ x ∈ cell n, ∀ z ∉ box₀, g (x + latticeVec z) = 0)
    (hF : IsPeriodic F) (hFi : IntegrableOn F (cell n)) :
    ∫ x, g x * F x = ∫ x in cell n, (∑ z ∈ box₀, g (x + latticeVec z)) * F x := by
  have hint : Integrable (fun x => g x * F x) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_of_isPeriodic hF hFi).integrable_smul_left_of_hasCompactSupport hg
        hg_supp
  rw [integral_eq_tsum_cell hint]
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hg_supp
  have hterm : ∀ z, IntegrableOn (fun x => g (x + latticeVec z) * F x) (cell n) := fun z =>
    hFi.bdd_mul (hg.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _)
  have hF' : ∀ z x, F (x + latticeVec z) = F x := hF
  calc ∑' z, ∫ x in cell n, g (x + latticeVec z) * F (x + latticeVec z)
      = ∑' z, ∫ x in cell n, g (x + latticeVec z) * F x := by simp only [hF']
    _ = ∑ z ∈ box₀, ∫ x in cell n, g (x + latticeVec z) * F x := by
        refine tsum_eq_sum fun z hz => setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        rw [hg_zero x hx z hz, zero_mul]
    _ = ∫ x in cell n, ∑ z ∈ box₀, g (x + latticeVec z) * F x :=
        (integral_finsetSum _ fun z _ => hterm z).symm
    _ = ∫ x in cell n, (∑ z ∈ box₀, g (x + latticeVec z)) * F x := by
        simp only [Finset.sum_mul]

/-! ### A cutoff whose lattice translates sum to one -/

/-- A smooth bump on `ℝⁿ`, equal to `1` on the ball of radius `n + 1` and supported in the ball
of radius `n + 2`. -/
private noncomputable def bump : ContDiffBump (0 : Vec n) where
  rIn := n + 1
  rOut := n + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private theorem bump_eq_one {y : Vec n} (hy : ‖y‖ ≤ n + 1) : bump y = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)

private theorem bump_eq_zero {y : Vec n} (hy : n + 2 ≤ ‖y‖) : bump y = 0 := by
  rw [← Function.notMem_support, bump.support_eq, mem_ball_zero_iff, not_lt]
  exact hy

private theorem norm_lt_of_bump_ne_zero {y : Vec n} (hy : bump y ≠ 0) : ‖y‖ < n + 2 := by
  by_contra h
  exact hy (bump_eq_zero (not_lt.1 h))

/-- The finite sum `∑_{z ∈ box₀} θ(y + z)` of lattice translates of the bump. -/
private noncomputable def bumpSum (y : Vec n) : ℝ := ∑ z ∈ box₀, bump (y + latticeVec z)

/-- The lattice sum `∑_{z ∈ ℤⁿ} θ(y + z)` of the bump. -/
private noncomputable def bumpTsum (y : Vec n) : ℝ := ∑' z : Fin n → ℤ, bump (y + latticeVec z)

private theorem bumpTsum_eq_bumpSum {y : Vec n} (hy : ‖y‖ ≤ n + 2) : bumpTsum y = bumpSum y :=
  tsum_eq_sum fun z hz => by
    by_contra h
    exact hz (mem_box₀ hy (norm_lt_of_bump_ne_zero h).le)

private theorem bumpTsum_add_latticeVec (y : Vec n) (w : Fin n → ℤ) :
    bumpTsum (y + latticeVec w) = bumpTsum y := by
  simp only [bumpTsum]
  rw [← (Equiv.addLeft w).tsum_eq (fun z => bump (y + latticeVec z))]
  refine tsum_congr fun z => ?_
  simp [latticeVec_add, add_assoc]

private theorem one_le_bumpSum {y : Vec n} (hy : ‖y‖ ≤ n + 2) : 1 ≤ bumpSum y := by
  set z₀ : Fin n → ℤ := fun i => -⌊y i⌋
  have hcell : y + latticeVec z₀ ∈ cell n := by
    convert sub_latticeVec_floor_mem_cell y using 1
    ext i
    simp [z₀, latticeVec, sub_eq_add_neg]
  have hn : ‖y + latticeVec z₀‖ ≤ n := norm_le_of_mem_cell hcell
  have h1 : bump (y + latticeVec z₀) = 1 := bump_eq_one (by linarith)
  have hmem : z₀ ∈ box₀ := mem_box₀ hy (by linarith)
  calc (1 : ℝ) = bump (y + latticeVec z₀) := h1.symm
    _ ≤ ∑ z ∈ box₀, bump (y + latticeVec z) :=
        Finset.single_le_sum (f := fun z => bump (y + latticeVec z)) (fun z _ => bump.nonneg)
          hmem

private theorem contDiff_bumpSum : ContDiff ℝ ∞ (bumpSum : Vec n → ℝ) :=
  ContDiff.sum fun _ _ => bump.contDiff.comp (contDiff_id.add contDiff_const)

/-- The cutoff `χ = θ / ∑_{z ∈ box₀} θ(· + z)`. -/
private noncomputable def cutoff (y : Vec n) : ℝ := bump y / bumpSum y

private theorem cutoff_eq_zero {y : Vec n} (hy : n + 2 ≤ ‖y‖) : cutoff y = 0 := by
  simp [cutoff, bump_eq_zero hy]

private theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff : Vec n → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ ≤ n + 2
  · exact bump.contDiff.contDiffAt.div contDiff_bumpSum.contDiffAt
      (zero_lt_one.trans_le (one_le_bumpSum hy)).ne'
  · have h0 : cutoff =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hy)]
        with y' hy'
      exact cutoff_eq_zero hy'.le
    exact contDiffAt_const.congr_of_eventuallyEq h0

private theorem support_cutoff_subset : Function.support (cutoff : Vec n → ℝ) ⊆
    Metric.ball 0 (n + 2) := fun y hy => by
  rw [mem_ball_zero_iff]
  by_contra h
  exact hy (cutoff_eq_zero (not_lt.1 h))

private theorem hasCompactSupport_cutoff : HasCompactSupport (cutoff : Vec n → ℝ) :=
  (bump (n := n)).hasCompactSupport.mono fun y hy h => hy (by simp [cutoff, h])

/-- The lattice translates of the cutoff sum to one near the cell. -/
private theorem sum_cutoff {y : Vec n} (hy : ‖y‖ ≤ n + 2) :
    ∑ z ∈ box₀, cutoff (y + latticeVec z) = 1 := by
  have hpos : 0 < bumpSum y := zero_lt_one.trans_le (one_le_bumpSum hy)
  have hterm : ∀ z, cutoff (y + latticeVec z) = bump (y + latticeVec z) / bumpSum y := by
    intro z
    by_cases h : bump (y + latticeVec z) = 0
    · simp [cutoff, h]
    · have hz : ‖y + latticeVec z‖ ≤ n + 2 := (norm_lt_of_bump_ne_zero h).le
      rw [cutoff, ← bumpTsum_eq_bumpSum hz, bumpTsum_add_latticeVec, bumpTsum_eq_bumpSum hy]
  rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.sum_div]
  exact div_self hpos.ne'

/-! ### The test field `χ ψ` -/

/-- The test field `χ ψ`, smooth with compact support. -/
private noncomputable def cutoffSmul (ψ : Vec n → Vec n) (y : Vec n) : Vec n := cutoff y • ψ y

private theorem contDiff_cutoffSmul {ψ : Vec n → Vec n} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (cutoffSmul ψ) :=
  contDiff_cutoff.smul hψ

private theorem hasCompactSupport_cutoffSmul (ψ : Vec n → Vec n) :
    HasCompactSupport (cutoffSmul ψ) :=
  hasCompactSupport_cutoff.smul_right

private theorem tsupport_cutoffSmul_subset (ψ : Vec n → Vec n) :
    tsupport (cutoffSmul ψ) ⊆ Metric.closedBall 0 (n + 2) :=
  closure_minimal ((Function.support_smul_subset_left _ _).trans
    (support_cutoff_subset.trans Metric.ball_subset_closedBall)) Metric.isClosed_closedBall

/-- The translates of `χ ψ` sum to `ψ` near the cell. -/
private theorem sum_cutoffSmul {ψ : Vec n → Vec n} (hψ_per : IsPeriodic ψ) {y : Vec n}
    (hy : ‖y‖ ≤ n + 2) : ∑ z ∈ box₀, cutoffSmul ψ (y + latticeVec z) = ψ y := by
  have hψ' : ∀ z x, ψ (x + latticeVec z) = ψ x := hψ_per
  simp only [cutoffSmul, hψ']
  rw [← Finset.sum_smul, sum_cutoff hy, one_smul]

/-- The translates of `∇·(χ ψ)` sum to `∇·ψ` near the cell. -/
private theorem sum_divergence_cutoffSmul {ψ : Vec n → Vec n} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_per : IsPeriodic ψ) {x : Vec n} (hx : ‖x‖ < n + 2) :
    ∑ z ∈ box₀, divergence (cutoffSmul ψ) (x + latticeVec z) = divergence ψ x := by
  have hVd : Differentiable ℝ (cutoffSmul ψ) :=
    (contDiff_cutoffSmul hψ).differentiable (by simp)
  have hEq : (fun y => ∑ z ∈ box₀, cutoffSmul ψ (y + latticeVec z)) =ᶠ[𝓝 x] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact sum_cutoffSmul hψ_per (mem_ball_zero_iff.1 hy).le
  have hD : HasFDerivAt (fun y => ∑ z ∈ box₀, cutoffSmul ψ (y + latticeVec z))
      (∑ z ∈ box₀, fderiv ℝ (cutoffSmul ψ) (x + latticeVec z)) x :=
    HasFDerivAt.fun_sum fun z _ =>
      (hasFDerivAt_comp_add_right (f := cutoffSmul ψ) (latticeVec z)).2 (hVd _).hasFDerivAt
  have hfd : fderiv ℝ ψ x = ∑ z ∈ box₀, fderiv ℝ (cutoffSmul ψ) (x + latticeVec z) := by
    rw [← hEq.fderiv_eq, hD.fderiv]
  simp only [divergence, hfd, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_comm

/-! ### Coordinates -/

/-- The coordinates of the gradient are the partial derivatives. -/
private theorem gradient_apply (w : Vec n → ℝ) (x : Vec n) (i : Fin n) :
    (∇ w x) i = fderiv ℝ w x (EuclideanSpace.single i 1) := by
  have h := EuclideanSpace.inner_single_left i (1 : ℝ) (∇ w x)
  rw [inner_gradient_right] at h
  simpa using h.symm

/-- The Euclidean inner product in coordinates. -/
private theorem inner_eq_sum (a c : Vec n) : ⟪a, c⟫ = ∑ i, a i * c i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The derivative of a coordinate of a vector field. -/
private theorem hasFDerivAt_coord {b : Vec n → Vec n} {x : Vec n} {B : Vec n →L[ℝ] Vec n}
    (h : HasFDerivAt b B x) (i : Fin n) :
    HasFDerivAt (fun y => b y i) ((EuclideanSpace.proj i).comp B) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x h

/-- The coordinates of a Bochner integral in `ℝⁿ`. -/
private theorem integral_apply_coord {f : Vec n → Vec n} (hf : Integrable f) (i : Fin n) :
    (∫ x, f x) i = ∫ x, f x i :=
  ((EuclideanSpace.proj i).integral_comp_comm hf).symm

/-! ### Integration by parts -/

/-- **Integration by parts against `H¹(𝕋ⁿ)`** (graph node `eq:stationary-u`, the torus integration
by parts it needs; `main-ndim-projection.tex` l.648–672 and l.1064–1072). For a smooth
`ℤⁿ`-periodic vector field `ψ` and `φ ∈ H¹(𝕋ⁿ)` with weak gradient `Dφ`,
`∫_{𝕋ⁿ} ψ·Dφ dx = −∫_{𝕋ⁿ} (∇·ψ) φ dx`. -/
theorem integral_inner_mul_weakGradient {ψ : Vec n → Vec n} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_per : IsPeriodic ψ) {φ : Vec n → ℝ} {Dφ : Vec n → Vec n}
    (hφ : IsPeriodicH1With φ Dφ) :
    ∫ x, ⟪ψ x, Dφ x⟫ ∂torusVolume = -∫ x, divergence ψ x * φ x ∂torusVolume := by
  obtain ⟨hφ_per, hDφ_per, hφ_L2, hDφ_L2, hweak⟩ := hφ
  have hφ_int : IntegrableOn φ (cell n) := by
    rw [IntegrableOn, ← torusVolume_eq_restrict_cell]
    exact hφ_L2.integrable one_le_two
  have hDφ_int : IntegrableOn Dφ (cell n) := by
    rw [IntegrableOn, ← torusVolume_eq_restrict_cell]
    exact hDφ_L2.integrable one_le_two
  have hφ_loc := locallyIntegrable_of_isPeriodic hφ_per hφ_int
  have hDφ_loc := locallyIntegrable_of_isPeriodic hDφ_per hDφ_int
  -- The test field `V = χ ψ` and its coordinates `Vᵢ`.
  have hV := contDiff_cutoffSmul hψ
  have hV_supp := hasCompactSupport_cutoffSmul ψ
  have hVi : ∀ i, ContDiff ℝ ∞ fun y => cutoffSmul ψ y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hV
  have hVi_supp : ∀ i, HasCompactSupport fun y => cutoffSmul ψ y i := fun i =>
    hV_supp.comp_left (g := fun v : Vec n => v i) (by simp)
  have hgrad_cont : ∀ i, Continuous (∇ fun y => cutoffSmul ψ y i) := fun i =>
    (InnerProductSpace.toDual ℝ (Vec n)).symm.continuous.comp
      ((hVi i).continuous_fderiv (by simp))
  have hgrad_supp : ∀ i, HasCompactSupport (∇ fun y => cutoffSmul ψ y i) := fun i =>
    ((hVi_supp i).fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm)
      (map_zero _)
  -- The weak gradient tested against `Vᵢ`, in the `i`-th coordinate.
  have hint1 : ∀ i, Integrable fun x => φ x • ∇ (fun y => cutoffSmul ψ y i) x := fun i =>
    hφ_loc.integrable_smul_right_of_hasCompactSupport (hgrad_cont i) (hgrad_supp i)
  have hint2 : ∀ i, Integrable fun x => cutoffSmul ψ x i • Dφ x := fun i =>
    hDφ_loc.integrable_smul_left_of_hasCompactSupport ((hVi i).continuous) (hVi_supp i)
  have hcomp : ∀ i, ∫ x, φ x * (∇ (fun y => cutoffSmul ψ y i) x) i =
      -∫ x, cutoffSmul ψ x i * Dφ x i := by
    intro i
    have h := congrArg (fun v : Vec n => v i) (hweak _ (hVi i) (hVi_supp i))
    simp only [WithLp.ofLp_neg, Pi.neg_apply] at h
    rw [integral_apply_coord (hint1 i), integral_apply_coord (hint2 i)] at h
    simpa only [PiLp.smul_apply, smul_eq_mul] using h
  have hdivV : ∀ x, ∑ i, (∇ (fun y => cutoffSmul ψ y i) x) i = divergence (cutoffSmul ψ) x := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_apply,
      (hasFDerivAt_coord ((hV.differentiable (by simp)) x).hasFDerivAt i).fderiv]
    rfl
  have key : ∫ x, divergence (cutoffSmul ψ) x * φ x = -∫ x, cutoff x * ⟪ψ x, Dφ x⟫ := by
    have hi1 : ∀ i, Integrable fun x => φ x * (∇ (fun y => cutoffSmul ψ y i) x) i := fun i => by
      simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hint1 i)
    have hi2 : ∀ i, Integrable fun x => cutoffSmul ψ x i * Dφ x i := fun i => by
      simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hint2 i)
    calc ∫ x, divergence (cutoffSmul ψ) x * φ x
        = ∫ x, ∑ i, φ x * (∇ (fun y => cutoffSmul ψ y i) x) i := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [← hdivV x, Finset.mul_sum, mul_comm]
      _ = ∑ i, ∫ x, φ x * (∇ (fun y => cutoffSmul ψ y i) x) i :=
          integral_finsetSum _ fun i _ => hi1 i
      _ = ∑ i, -∫ x, cutoffSmul ψ x i * Dφ x i := Finset.sum_congr rfl fun i _ => hcomp i
      _ = -∫ x, ∑ i, cutoffSmul ψ x i * Dφ x i := by
          rw [integral_finsetSum _ fun i _ => hi2 i, Finset.sum_neg_distrib]
      _ = -∫ x, cutoff x * ⟪ψ x, Dφ x⟫ := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [← inner_eq_sum, cutoffSmul, real_inner_smul_left]
  -- Fold both sides back onto the cell.
  have hdiv_cont : Continuous (divergence (cutoffSmul ψ)) :=
    continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hV.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdiv_supp : HasCompactSupport (divergence (cutoffSmul ψ)) :=
    hV_supp.mono' fun x hx => support_fderiv_subset ℝ fun h => hx (by simp [divergence, h])
  have hdiv_zero : ∀ x ∈ cell n, ∀ z ∉ box₀, divergence (cutoffSmul ψ) (x + latticeVec z) = 0 := by
    intro x hx z hz
    have hnot : x + latticeVec z ∉ tsupport (cutoffSmul ψ) := fun hmem =>
      hz (mem_box₀ (by linarith [norm_le_of_mem_cell hx])
        (mem_closedBall_zero_iff.1 (tsupport_cutoffSmul_subset ψ hmem)))
    have h0 : fderiv ℝ (cutoffSmul ψ) (x + latticeVec z) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [divergence, h0]
  have hcut_zero : ∀ x ∈ cell n, ∀ z ∉ box₀, cutoff (x + latticeVec z) = 0 := by
    intro x hx z hz
    by_contra h
    exact hz (mem_box₀ (by linarith [norm_le_of_mem_cell hx])
      (mem_ball_zero_iff.1 (support_cutoff_subset h)).le)
  have hψDφ_per : IsPeriodic fun x => ⟪ψ x, Dφ x⟫ := fun z x => by
    simp only [hψ_per z x, hDφ_per z x]
  have hψDφ_int : IntegrableOn (fun x => ⟪ψ x, Dφ x⟫) (cell n) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec n) n).exists_bound_of_continuousOn
      hψ.continuous.continuousOn
    refine Integrable.mono' (hDφ_int.norm.const_mul C)
      (hψ.continuous.aestronglyMeasurable.inner hDφ_int.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_cell fun x hx => ?_
    calc ‖⟪ψ x, Dφ x⟫‖ ≤ ‖ψ x‖ * ‖Dφ x‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖Dφ x‖ := mul_le_mul_of_nonneg_right
          (hC x (mem_closedBall_zero_iff.2 (norm_le_of_mem_cell hx))) (norm_nonneg _)
  rw [integral_mul_eq_setIntegral_cell hdiv_cont hdiv_supp hdiv_zero hφ_per hφ_int,
    integral_mul_eq_setIntegral_cell contDiff_cutoff.continuous hasCompactSupport_cutoff
      hcut_zero hψDφ_per hψDφ_int] at key
  have e1 : ∫ x in cell n, (∑ z ∈ box₀, divergence (cutoffSmul ψ) (x + latticeVec z)) * φ x =
      ∫ x in cell n, divergence ψ x * φ x :=
    setIntegral_congr_fun measurableSet_cell fun x hx => by
      rw [sum_divergence_cutoffSmul hψ hψ_per (by linarith [norm_le_of_mem_cell hx])]
  have e2 : ∫ x in cell n, (∑ z ∈ box₀, cutoff (x + latticeVec z)) * ⟪ψ x, Dφ x⟫ =
      ∫ x in cell n, ⟪ψ x, Dφ x⟫ :=
    setIntegral_congr_fun measurableSet_cell fun x hx => by
      rw [sum_cutoff (by linarith [norm_le_of_mem_cell hx]), one_mul]
  rw [e1, e2] at key
  rw [torusVolume_eq_restrict_cell, key, neg_neg]

end StationaryKFP
