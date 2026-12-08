/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.PeriodicSupBound
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fiber domination on `𝒮_M`

Every derivative of a function `f` of the class `𝒮_M` (Definition `def:SM`,
`main-ndim-projection.tex`, commit `1f1676f`, l.1590–1597) is dominated, uniformly in the
position, by a function of the velocity with finite Gaussian moments of every order
(`MemSM.exists_iteratedFDeriv_le`): for every `k` there is `G` with `‖Dᵏ f(x, y)‖ ≤ G(y)` for all
`x, y` and `∫ (1 + |y|)ᴺ G(y) M(y) dy < ∞` for every `N`.

This is exactly the regularity premise `hf_dom` of `hasFDerivAt_integral_mul_maxwellian`,
`maxwellianProjection_mul_transportOperator` and its specializations (graph node
`lem:T-structure#polynomial-moment`, l.1203–1222, proof l.1271–1276), whose source use sites apply
them to functions `h, r ∈ 𝒮_M` (`q = Πh`, `r = (I − Π)h`, l.2122–2125). It realizes, for `𝒮_M`,
the claim of l.2135–2136 that, since `h, R ∈ 𝒮_M`, the `x`-differentiations and polynomial
velocity moment pairings of `sec:conditional-stationary-flux` are classical.

The dominating function is `G(y) = 2ⁿ ∑_{j ≤ n} ∫_{𝕋ⁿ} ‖Dᵏ⁺ʲ f(x', y)‖ dx'`. The bound is the sup
bound `IsPeriodic.norm_le_sum_integral_norm_iteratedFDeriv` of
`StationaryKFP.Torus.PeriodicSupBound`, applied for each `y` to the periodic fiber map
`x ↦ Dᵏ f(x, y)`, whose `x`-derivatives of order `j` are dominated by `‖Dᵏ⁺ʲ f‖`. The moments are
finite by Fubini's theorem for `M(y) dx dy = dx ⊗ M(y) dy`, because
`(1 + |y|)ᴺ ‖Dᵏ⁺ʲ f‖ ∈ L²(M dx dy) ⊂ L¹(M dx dy)` by the definition of `𝒮_M`.

This is infrastructure, not a graph node.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- The `j`-th derivative of the `k`-th derivative has the norm of the `(k + j)`-th
derivative. -/
private theorem norm_iteratedFDeriv_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (j k : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) p‖ = ‖iteratedFDeriv ℝ (k + j) f p‖ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv (f := iteratedFDeriv ℝ k f), fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih, show k + 1 + j = k + (j + 1) by omega]

/-- The `x`-derivatives of the fiber map `x ↦ D^k f(x, y)` are dominated by the full derivatives
of `f`. -/
private theorem norm_iteratedFDeriv_fiber_le {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f)
    (k j : ℕ) (x y : Vec n) :
    ‖iteratedFDeriv ℝ j (fun x' => iteratedFDeriv ℝ k f (x', y)) x‖ ≤
      ‖iteratedFDeriv ℝ (k + j) f (x, y)‖ := by
  have hH : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) := hf.iteratedFDeriv_right (mod_cast le_top)
  set L := ContinuousLinearMap.inl ℝ (Vec n) (Vec n)
  have hfun : (fun x' => iteratedFDeriv ℝ k f (x', y)) =
      (fun p => iteratedFDeriv ℝ k f (p + ((0 : Vec n), y))) ∘ L := by
    funext x'; simp [L]
  have hHt : ContDiff ℝ ∞ fun p => iteratedFDeriv ℝ k f (p + ((0 : Vec n), y)) :=
    hH.comp (contDiff_id.add contDiff_const)
  rw [hfun, L.iteratedFDeriv_comp_right hHt x (mod_cast le_top), iteratedFDeriv_comp_add_right]
  calc _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (L x + (0, y))‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) (L x + (0, y))‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
          ContinuousLinearMap.norm_inl_le_one _ _ _
    _ = ‖iteratedFDeriv ℝ (k + j) f (x, y)‖ := by
        rw [mul_one, norm_iteratedFDeriv_iteratedFDeriv]; simp [L]

/-- The fiber map `x ↦ D^k f(x, y)` of a function periodic in position is periodic. -/
private theorem isPeriodic_iteratedFDeriv_fiber {f : Vec n × Vec n → ℝ}
    (hper : IsPeriodicInPosition f) (k : ℕ) (y : Vec n) :
    IsPeriodic fun x => iteratedFDeriv ℝ k f (x, y) := fun z x => by
  have h : (fun p : Vec n × Vec n => f (p + (latticeVec z, 0))) = f := by
    funext p
    obtain ⟨p₁, p₂⟩ := p
    simpa using hper z p₁ p₂
  have h2 : ((x + latticeVec z, y) : Vec n × Vec n) = (x, y) + (latticeVec z, 0) := by simp
  dsimp only
  rw [h2, ← iteratedFDeriv_comp_add_right, h]

/-- **Fiber domination on `𝒮_M`** (infrastructure, no graph node; Definition `def:SM`,
l.1590–1597, for the claim of l.2135–2136). For `f ∈ 𝒮_M` and every order `k`, the `k`-th
derivative `Dᵏ f(x, y)` is dominated uniformly in `x` by a function `G(y)` with
`∫ (1 + |y|)ᴺ G(y) M(y) dy < ∞` for every `N`. This is the premise `hf_dom` of the identities of
`lem:T-structure#polynomial-moment` (l.1203–1222). -/
theorem MemSM.exists_iteratedFDeriv_le {f : Vec n × Vec n → ℝ} (hf : MemSM f) (k : ℕ) :
    ∃ G : Vec n → ℝ, (∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y) ∧
      ∀ x y, ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ G y := by
  obtain ⟨hsmooth, hper, hL2⟩ := hf
  have hcont : ∀ i, Continuous (iteratedFDeriv ℝ i f) := fun i =>
    hsmooth.continuous_iteratedFDeriv (mod_cast le_top)
  have hfib_int : ∀ i y,
      Integrable (fun x' => ‖iteratedFDeriv ℝ i f (x', y)‖) torusVolume := fun i y =>
    (((isPeriodic_iteratedFDeriv_fiber hper i y).memLp_top
      ((hcont i).comp (continuous_id.prodMk continuous_const))).integrable le_top).norm
  refine ⟨fun y => 2 ^ n * ∑ j ∈ Finset.range (n + 1),
    ∫ x', ‖iteratedFDeriv ℝ (k + j) f (x', y)‖ ∂torusVolume, fun N => ?_, fun x y => ?_⟩
  · have hterm : ∀ j, Integrable fun y => (1 + ‖y‖) ^ N *
        (∫ x', ‖iteratedFDeriv ℝ (k + j) f (x', y)‖ ∂torusVolume) * maxwellian y := by
      intro j
      have h := hL2 N (k + j)
      rw [gaussianPhaseMeasure_eq_torusVolume_prod] at h
      have h2 := (h.integrable one_le_two).integral_prod_right
      rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
        measurable_ofReal_maxwellian (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
      refine h2.congr (ae_of_all _ fun y => ?_)
      simp only [integral_const_mul, smul_eq_mul, ENNReal.toReal_ofReal (maxwellian_pos y).le]
      ring
    refine ((integrable_finsetSum (Finset.range (n + 1)) fun j _ => hterm j).const_mul
      (2 ^ n)).congr (ae_of_all _ fun y => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have hfib : ContDiff ℝ ∞ fun x' => iteratedFDeriv ℝ k f (x', y) :=
      (hsmooth.iteratedFDeriv_right (mod_cast le_top)).comp (contDiff_id.prodMk contDiff_const)
    refine ((isPeriodic_iteratedFDeriv_fiber hper k y).norm_le_sum_integral_norm_iteratedFDeriv
      hfib x).trans ?_
    dsimp only
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    refine integral_mono ?_ (hfib_int _ y) fun x' => norm_iteratedFDeriv_fiber_le hsmooth k j x' y
    exact ((((isPeriodic_iteratedFDeriv_fiber hper k y).isPeriodic_iteratedFDeriv j).memLp_top
      (hfib.continuous_iteratedFDeriv (mod_cast le_top))).integrable le_top).norm

end StationaryKFP
