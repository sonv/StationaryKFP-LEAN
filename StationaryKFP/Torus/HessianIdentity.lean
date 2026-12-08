/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Second and third derivatives on the flat torus

Graph node `ext:fourier-torus` of `main-ndim-projection.tex` (commit `1f1676f`). On the flat torus
`𝕋ⁿ = ℝⁿ/ℤⁿ` the source uses `‖D²u‖_{L²} = ‖Δu‖_{L²}` (l.3061–3062) and "the Fourier equivalence
on the flat torus" `∑ₖ ‖Δ ∂ₖu‖²_{L²} ∼ ‖D³u‖²_{L²}` (l.3232–3239). Matrix norms are Frobenius
norms (l.450), and the project uses the same convention for tensors, so
`‖D²u‖²_{L²} = ∫ ∑ᵢⱼ (∂ᵢ∂ⱼu)²` and `‖D³u‖²_{L²} = ∫ ∑ᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)²`.
With these norms both statements are exact identities, which imply the source's two-sided
equivalence. For smooth `ℤⁿ`-periodic `u` this file proves them in squared form:

* `integral_sum_sq_second_partials_eq_integral_sq_laplacian`:
  `∫_{𝕋ⁿ} ∑ᵢⱼ (∂ᵢ∂ⱼu)² dx = ∫_{𝕋ⁿ} (Δu)² dx`;
* `integral_sum_sq_third_partials_eq_sum_integral_sq_laplacian`:
  `∫_{𝕋ⁿ} ∑ᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)² dx = ∑ₖ ∫_{𝕋ⁿ} (Δ ∂ₖu)² dx`.

The proof uses no Fourier series. It integrates by parts twice with
`integral_fderiv_eq_zero_of_isPeriodic`: for smooth periodic `g` and `h`,
`∫ ∂_a g ∂_b h = −∫ g ∂_a∂_b h = −∫ g ∂_b∂_a h = ∫ ∂_b g ∂_a h`.
With `g = ∂ⱼu` and `h = ∂ᵢu`, and the symmetry of the Hessian, this gives
`∫ (∂ᵢ∂ⱼu)² = ∫ ∂ᵢ∂ᵢu ∂ⱼ∂ⱼu`; summing over `i` and `j` gives `∫ (Δu)²`.
The third-order identity is the second-order one for each `∂ₖu`, since
`∂ᵢ∂ⱼ(∂ₖu) = ∂ᵢ∂ⱼ∂ₖu`.
-/

public section

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace StationaryKFP

variable {n : ℕ}

/-! ### Integrals of continuous functions over the unit cell -/

/-- The closed unit cube `[0,1]ⁿ` is compact. -/
private theorem isCompact_closedCube : IsCompact {x : Vec n | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  have h : {x : Vec n | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def, forall_and]
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- A continuous function is integrable on `𝕋ⁿ`. -/
private theorem integrable_torusVolume_of_continuous {g : Vec n → ℝ} (hg : Continuous g) :
    Integrable g torusVolume :=
  (hg.continuousOn.integrableOn_compact isCompact_closedCube).mono_set
    fun _ hx i => Ioo_subset_Icc_self (hx i)

/-- The integral over `𝕋ⁿ` of a double sum of continuous functions is the double sum of the
integrals. -/
private theorem integral_sum_sum {F : Fin n → Fin n → Vec n → ℝ}
    (hF : ∀ i j, Continuous (F i j)) :
    ∫ x, ∑ i, ∑ j, F i j x ∂torusVolume = ∑ i, ∑ j, ∫ x, F i j x ∂torusVolume := by
  rw [integral_finsetSum _ fun i _ => integrable_torusVolume_of_continuous
    (continuous_finsetSum _ fun j _ => hF i j)]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ fun j _ => integrable_torusVolume_of_continuous (hF i j)

/-! ### Derivatives of partial derivatives -/

/-- The derivative of `y ↦ H(y) c` for an operator-valued `H`: `∂_a (H c) = (∂_a H) c`. -/
private theorem fderiv_apply_const_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Vec n → E →L[ℝ] F}
    {x : Vec n} (hH : DifferentiableAt ℝ H x) (c : E) (a : Vec n) :
    fderiv ℝ (fun y => H y c) x a = fderiv ℝ H x a c := by
  rw [(hH.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).fderiv]
  simp

/-- The second partial derivatives of a smooth function are continuous. -/
private theorem continuous_fderiv_fderiv_apply {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w)
    (a b : Vec n) : Continuous fun x => fderiv ℝ (fderiv ℝ w) x a b :=
  (((contDiff_infty_iff_fderiv.1 hw).2.continuous_fderiv (by simp)).clm_apply
    continuous_const).clm_apply continuous_const

/-! ### Two integrations by parts -/

/-- **Two integrations by parts on `𝕋ⁿ`.** For smooth `ℤⁿ`-periodic `g` and `h`,
`∫ ∂_a g ∂_b h = −∫ g ∂_a∂_b h = −∫ g ∂_b∂_a h = ∫ ∂_b g ∂_a h`. -/
private theorem integral_fderiv_mul_fderiv_comm {g h : Vec n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hg_per : IsPeriodic g) (hh_per : IsPeriodic h) (a b : Vec n) :
    ∫ x, fderiv ℝ g x a * fderiv ℝ h x b ∂torusVolume =
      ∫ x, fderiv ℝ g x b * fderiv ℝ h x a ∂torusVolume := by
  have hDg : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_infty_iff_fderiv.1 hg).2
  have hDh : ContDiff ℝ ∞ (fderiv ℝ h) := (contDiff_infty_iff_fderiv.1 hh).2
  -- `g ∂_v h` is `C¹` and periodic, so its derivatives have integral zero.
  have hR_cd : ∀ v, ContDiff ℝ 1 fun y => g y * fderiv ℝ h y v := fun v =>
    contDiff_infty.1 (hg.mul (hDh.clm_apply contDiff_const)) 1
  have hR_per : ∀ v, IsPeriodic fun y => g y * fderiv ℝ h y v := fun v z y => by
    simp only [hg_per z y, isPeriodic_fderiv hh_per z y]
  have hR_deriv : ∀ v w x, fderiv ℝ (fun y => g y * fderiv ℝ h y v) x w =
      fderiv ℝ g x w * fderiv ℝ h x v + g x * fderiv ℝ (fderiv ℝ h) x w v := by
    intro v w x
    have hd := ((hg.differentiable (by simp)) x).hasFDerivAt.fun_mul
      (hasFDerivAt_fderiv_apply ((hDh.differentiable (by simp)) x) v)
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  -- Pointwise, `∂_a g ∂_b h − ∂_b g ∂_a h = ∂_a (g ∂_b h) − ∂_b (g ∂_a h)`.
  have hpt : ∀ x, fderiv ℝ g x a * fderiv ℝ h x b - fderiv ℝ g x b * fderiv ℝ h x a =
      fderiv ℝ (fun y => g y * fderiv ℝ h y b) x a -
        fderiv ℝ (fun y => g y * fderiv ℝ h y a) x b := by
    intro x
    rw [hR_deriv, hR_deriv, (hh.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b]
    ring
  have hR_cont : ∀ v w, Continuous fun x => fderiv ℝ (fun y => g y * fderiv ℝ h y v) x w :=
    fun v w => ((hR_cd v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont : ∀ v w, Continuous fun x => fderiv ℝ g x v * fderiv ℝ h x w := fun v w =>
    (hDg.continuous.clm_apply continuous_const).fun_mul
      (hDh.continuous.clm_apply continuous_const)
  have h0 : ∫ x, (fderiv ℝ g x a * fderiv ℝ h x b - fderiv ℝ g x b * fderiv ℝ h x a)
      ∂torusVolume = 0 := by
    simp only [hpt]
    rw [integral_sub (integrable_torusVolume_of_continuous (hR_cont b a))
        (integrable_torusVolume_of_continuous (hR_cont a b)),
      integral_fderiv_eq_zero_of_isPeriodic (hR_cd b) (hR_per b) a,
      integral_fderiv_eq_zero_of_isPeriodic (hR_cd a) (hR_per a) b, sub_zero]
  rw [integral_sub (integrable_torusVolume_of_continuous (hcont a b))
    (integrable_torusVolume_of_continuous (hcont b a))] at h0
  exact sub_eq_zero.1 h0

/-- `∫_{𝕋ⁿ} (∂_a∂_b u)² = ∫_{𝕋ⁿ} ∂_a∂_a u ∂_b∂_b u` for smooth `ℤⁿ`-periodic `u`. -/
private theorem integral_sq_fderiv_fderiv {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hper : IsPeriodic u) (a b : Vec n) :
    ∫ x, (fderiv ℝ (fderiv ℝ u) x a b) ^ 2 ∂torusVolume =
      ∫ x, fderiv ℝ (fderiv ℝ u) x a a * fderiv ℝ (fderiv ℝ u) x b b ∂torusVolume := by
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hu).2
  have hd : ∀ x, DifferentiableAt ℝ (fderiv ℝ u) x := fun x => hDu.differentiable (by simp) x
  have hpart : ∀ v, ContDiff ℝ ∞ fun y => fderiv ℝ u y v := fun v =>
    hDu.clm_apply contDiff_const
  have hpart_per : ∀ v, IsPeriodic fun y => fderiv ℝ u y v := fun v z y => by
    simp only [isPeriodic_fderiv hper z y]
  have hsym : ∀ x, IsSymmSndFDerivAt ℝ u x := fun x =>
    hu.contDiffAt.isSymmSndFDerivAt (by simp)
  calc ∫ x, (fderiv ℝ (fderiv ℝ u) x a b) ^ 2 ∂torusVolume
      = ∫ x, fderiv ℝ (fun y => fderiv ℝ u y b) x a *
          fderiv ℝ (fun y => fderiv ℝ u y a) x b ∂torusVolume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [fderiv_apply_const_apply (hd x), fderiv_apply_const_apply (hd x), (hsym x).eq b a,
          sq]
    _ = ∫ x, fderiv ℝ (fun y => fderiv ℝ u y b) x b *
          fderiv ℝ (fun y => fderiv ℝ u y a) x a ∂torusVolume :=
        integral_fderiv_mul_fderiv_comm (hpart b) (hpart a) (hpart_per b) (hpart_per a) a b
    _ = ∫ x, fderiv ℝ (fderiv ℝ u) x a a * fderiv ℝ (fderiv ℝ u) x b b ∂torusVolume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [fderiv_apply_const_apply (hd x), fderiv_apply_const_apply (hd x), mul_comm]

/-! ### The identities -/

/-- **`‖D²u‖_{L²(𝕋ⁿ)} = ‖Δu‖_{L²(𝕋ⁿ)}`, squared** (graph node `ext:fourier-torus`,
`main-ndim-projection.tex` l.3061–3062, with the Frobenius norm of l.450): for smooth
`ℤⁿ`-periodic `u`, `∫_{𝕋ⁿ} ∑ᵢⱼ (∂ᵢ∂ⱼu)² dx = ∫_{𝕋ⁿ} (Δu)² dx`. -/
theorem integral_sum_sq_second_partials_eq_integral_sq_laplacian {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodic u) :
    ∫ x, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 ∂torusVolume =
      ∫ x, (Δ u x) ^ 2 ∂torusVolume := by
  have hΔ : ∀ x, (Δ u x) ^ 2 = ∑ i, ∑ j,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    intro x
    rw [laplacian_eq_sum, sq, Finset.sum_mul_sum]
  have hc : ∀ a b : Vec n, Continuous fun x => fderiv ℝ (fderiv ℝ u) x a b :=
    continuous_fderiv_fderiv_apply hu
  simp only [hΔ]
  rw [integral_sum_sum fun i j => (hc _ _).fun_pow 2,
    integral_sum_sum fun i j => (hc _ _).fun_mul (hc _ _)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    integral_sq_fderiv_fderiv hu hper _ _

/-- **`∑ₖ ‖Δ ∂ₖu‖²_{L²(𝕋ⁿ)} = ‖D³u‖²_{L²(𝕋ⁿ)}`** (graph node `ext:fourier-torus`,
`main-ndim-projection.tex` l.3232–3239, the Fourier equivalence on the flat torus, here an exact
identity, with the Frobenius norm of l.450): for smooth `ℤⁿ`-periodic `u`,
`∫_{𝕋ⁿ} ∑ᵢⱼₖ (∂ᵢ∂ⱼ∂ₖu)² dx = ∑ₖ ∫_{𝕋ⁿ} (Δ ∂ₖu)² dx`. -/
theorem integral_sum_sq_third_partials_eq_sum_integral_sq_laplacian {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodic u) :
    ∫ x, ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ^ 2 ∂torusVolume =
      ∑ k, ∫ x, (Δ (fun y => fderiv ℝ u y (EuclideanSpace.single k 1)) x) ^ 2
        ∂torusVolume := by
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hu).2
  have hD2u : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u)) := (contDiff_infty_iff_fderiv.1 hDu).2
  have hpart : ∀ v, ContDiff ℝ ∞ fun y => fderiv ℝ u y v := fun v =>
    hDu.clm_apply contDiff_const
  have hpart_per : ∀ v, IsPeriodic fun y => fderiv ℝ u y v := fun v z y => by
    simp only [isPeriodic_fderiv hper z y]
  -- `∂_a∂_b (∂_v u) = ∂_a∂_b∂_v u`.
  have hid : ∀ (v a b x : Vec n), fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x a b v := by
    intro v a b x
    have hd1 : ∀ y, DifferentiableAt ℝ (fderiv ℝ u) y := fun y =>
      hDu.differentiable (by simp) y
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x := hD2u.differentiable (by simp) x
    have hd3 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y b) x :=
      (hD2u.clm_apply contDiff_const).differentiable (by simp) x
    have hdv : DifferentiableAt ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x :=
      (contDiff_infty_iff_fderiv.1 (hpart v)).2.differentiable (by simp) x
    have hfun : (fun y => fderiv ℝ (fun y => fderiv ℝ u y v) y b) =
        fun y => fderiv ℝ (fderiv ℝ u) y b v :=
      funext fun y => fderiv_apply_const_apply (hd1 y) v b
    calc fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x a b
        = fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ u y v) y b) x a :=
          (fderiv_apply_const_apply hdv b a).symm
      _ = fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y b v) x a := by rw [hfun]
      _ = fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y b) x a v :=
          fderiv_apply_const_apply hd3 v a
      _ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x a b v := by
          rw [fderiv_apply_const_apply hd2 b a]
  -- Reorder the triple sum so that the outer sum is over `k`.
  have hpt : ∀ x, ∑ i, ∑ j, ∑ k, (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) ^ 2 =
      ∑ k, ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single k 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 := by
    intro x
    simp only [hid]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  simp only [hpt]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ =>
      integral_sum_sq_second_partials_eq_integral_sq_laplacian (hpart _) (hpart_per _)
  · intro k _
    exact integrable_torusVolume_of_continuous (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (continuous_fderiv_fderiv_apply (hpart _) _ _).fun_pow 2)

end StationaryKFP
