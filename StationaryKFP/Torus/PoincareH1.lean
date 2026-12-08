/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.Poincare
import StationaryKFP.Torus.WeightedPoincare
import StationaryKFP.Torus.AnchoredPoincare
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Basic
import StationaryKFP.Calculus.Coordinates

/-!
# The Poincaré inequalities on `H¹(𝕋ⁿ)`

The source is `main-ndim-projection.tex` at commit `1f1676f`. The `H¹` clauses of the
external inputs `ext:poincare-torus` (l.1891–1892) and `ext:weighted-poincare-torus` (named at
l.2022–2023) and of the graph node `eq:anchored-poincare` (l.1859–1893). Each target is the
limit of its `C¹` form (`exists_integral_sq_sub_integral_le`, `exists_torusL2Norm_sub_integral_le`,
`exists_integral_sq_mul_le_weighted`, `exists_torusL2Norm_le_anchored`) along the approximants of
the density lemma (`Torus/H1Density`), with the constant of that form chosen at the same place
(ruling R6).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The targets -/

/-- **The Poincaré–Wirtinger inequality on `H¹`, real form** (graph node `ext:poincare-torus`,
l.1891–1892): `∫ (f − f̄)² ≤ C ∫ |Df|²` for every `f ∈ H¹(𝕋ⁿ)`, with `C` from `n` only. The `H¹`
form of `exists_integral_sq_sub_integral_le` (`Torus/Poincare`). Route: the density lemma's
approximants have the mean of `f`, so `v_N − f̄ → f − f̄` and `∇v_N → Df` in `L²`; pass to the
limit with the bilinear continuity of `Torus/H1Limits`. -/
theorem exists_integral_sq_sub_integral_le_h1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Vec n → ℝ) (Df : Vec n → Vec n), IsPeriodicH1With f Df →
      ∫ x, (f x - ∫ y, f y ∂torusVolume) ^ 2 ∂torusVolume ≤
        C * ∫ x, ‖Df x‖ ^ 2 ∂torusVolume := by
  obtain ⟨C, hC, hsm⟩ := exists_integral_sq_sub_integral_le (n := n)
  refine ⟨C, hC, fun f Df hf => ?_⟩
  obtain ⟨v, hv, -, hv_mean, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hf
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  set m := ∫ y, f y ∂torusVolume
  have h0' : Tendsto (fun N => torusL2Norm (fun x => (v N x - m) - (f x - m))) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right] using h0
  have hA := tendsto_integral_sq_of_tendsto_torusL2Norm
    (hf.2.2.1.sub (memLp_const m)) h0'
  have hB := tendsto_integral_norm_sq_of_tendsto_torusL2Norm hf.2.2.2.1 h1
  refine le_of_tendsto_of_tendsto' hA (tendsto_const_nhds.mul hB) fun N => ?_
  have h := hsm (v N) ((hv N).of_le (by simp))
  rwa [hv_mean N] at h

/-- **The Poincaré–Wirtinger inequality on `H¹`, norm form** (graph node `ext:poincare-torus`,
l.1891–1892): `‖f − f̄‖_{L²} ≤ C ‖Df‖_{L²}` for every `f ∈ H¹(𝕋ⁿ)`, with `C` from `n` only. The
`H¹` form of `exists_torusL2Norm_sub_integral_le`. Route: as for the real form, with the
continuity of `eLpNorm` (`tendsto_eLpNorm_of_tendsto_eLpNorm_sub`, `Torus/H1Limits`). -/
theorem exists_torusL2Norm_sub_integral_le_h1 :
    ∃ C : ℝ≥0, ∀ (f : Vec n → ℝ) (Df : Vec n → Vec n), IsPeriodicH1With f Df →
      torusL2Norm (fun x => f x - ∫ y, f y ∂torusVolume) ≤ C * torusL2Norm Df := by
  obtain ⟨C, hsm⟩ := exists_torusL2Norm_sub_integral_le (n := n)
  refine ⟨C, fun f Df hf => ?_⟩
  obtain ⟨v, hv, -, hv_mean, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hf
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  set m := ∫ y, f y ∂torusVolume
  have h0' : Tendsto (fun N => torusL2Norm (fun x => (v N x - m) - (f x - m))) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right] using h0
  have hA := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h0'
  have hB := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h1
  refine le_of_tendsto_of_tendsto' hA (ENNReal.Tendsto.const_mul hB (Or.inr ENNReal.coe_ne_top))
    fun N => ?_
  have h := hsm (v N) ((hv N).of_le (by simp))
  rwa [hv_mean N] at h

/-- **The weighted Poincaré inequality on `H¹`** (graph node `ext:weighted-poincare-torus`, named
at l.2022–2023): for a weight `ρ` with `0 < lo ≤ ρ ≤ hi` a.e. and `θ ∈ H¹(𝕋ⁿ)` with `∫ θ ρ = 0`,
`∫ θ² ρ ≤ (hi/lo) C ∫ |Dθ|² ρ`, with `C` from `n` only, chosen before `lo`, `hi`, `ρ` and `θ`.
The `H¹` form of `exists_integral_sq_mul_le_weighted` (`Torus/WeightedPoincare`); `ρ`
need not be a probability density. Route: the smooth form at `v_N − c_N`, where
`c_N = ∫ v_N ρ / ∫ ρ → ∫ θ ρ / ∫ ρ = 0` (`∫ ρ ≥ lo > 0`, the continuity of a weighted mean), and
the bilinear continuity with the bounded weight `ρ` (both from `Torus/H1Limits`); or the `H¹`
Poincaré inequality above with `∫ θ² ρ ≤ ∫ (θ − θ̄)² ρ ≤ hi ∫ (θ − θ̄)²`. -/
theorem exists_integral_sq_mul_le_weighted_h1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lo hi : ℝ) (ρ θ : Vec n → ℝ) (Dθ : Vec n → Vec n), 0 < lo →
      AEStronglyMeasurable ρ torusVolume → (∀ᵐ x ∂torusVolume, lo ≤ ρ x ∧ ρ x ≤ hi) →
      IsPeriodicH1With θ Dθ → ∫ x, θ x * ρ x ∂torusVolume = 0 →
      ∫ x, θ x ^ 2 * ρ x ∂torusVolume ≤ hi / lo * C * ∫ x, ‖Dθ x‖ ^ 2 * ρ x ∂torusVolume := by
  obtain ⟨C, hC, hsm⟩ := exists_integral_sq_mul_le_weighted (n := n)
  refine ⟨C, hC, fun lo hi ρ θ Dθ hlo hρm hρ hθ hθ0 => ?_⟩
  obtain ⟨v, hv, -, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hθ
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  have hhi : ∀ᵐ x ∂torusVolume, ‖ρ x‖ ≤ hi := by
    filter_upwards [hρ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hlo.le.trans hx.1)]
    exact hx.2
  have hρ_top : MemLp ρ ⊤ torusVolume := memLp_top_of_bound hρm hi hhi
  have hρ2 : MemLp ρ 2 torusVolume := MemLp.of_bound hρm hi hhi
  -- the weighted mean of `ρ` is positive
  have hρint : Integrable ρ torusVolume := hρ2.integrable one_le_two
  have hmass : lo ≤ ∫ x, ρ x ∂torusVolume := by
    have h1' : ∫ _x, lo ∂torusVolume ≤ ∫ x, ρ x ∂torusVolume :=
      integral_mono_ae (integrable_const lo) hρint (by filter_upwards [hρ] with x hx; exact hx.1)
    have hvol : (torusVolume : Measure (Vec n)).real univ = 1 := by
      rw [measureReal_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one]
    simpa [integral_const, hvol] using h1'
  have hmpos : 0 < ∫ x, ρ x ∂torusVolume := hlo.trans_le hmass
  -- the corrected approximants `v_N − c_N` have `ρ`-mean zero
  set c : ℕ → ℝ := fun N => (∫ x, v N x * ρ x ∂torusVolume) / ∫ x, ρ x ∂torusVolume
  have hcl : Tendsto c atTop (𝓝 0) := by
    have h := tendsto_integral_mul_of_tendsto_torusL2Norm hρ2 h0
    simp only [mul_comm (ρ _)] at h
    rw [hθ0] at h
    simpa using h.div_const (∫ x, ρ x ∂torusVolume)
  have hvc : Tendsto (fun N => torusL2Norm (fun x => (v N x - c N) - θ x)) atTop (𝓝 0) := by
    have hconst : ∀ N, torusL2Norm (fun _ : Vec n => c N) ≤ ENNReal.ofReal |c N| := by
      intro N
      have h := eLpNorm_le_of_ae_bound (μ := torusVolume) (p := 2)
        (f := fun _ : Vec n => c N) (C := |c N|) aestronglyMeasurable_const
        (ae_of_all _ fun _ => le_of_eq (Real.norm_eq_abs _))
      rwa [Measure.restrict_apply_univ, volume_unitCube, ENNReal.one_rpow, one_mul] at h
    have hc' : Tendsto (fun N => torusL2Norm (fun _ : Vec n => c N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
        hconst
      simpa using ENNReal.tendsto_ofReal hcl.abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using h0.add hc') (fun _ => zero_le) fun N => ?_
    have e : (fun x => (v N x - c N) - θ x) = fun x => (v N x - θ x) + (-(c N)) := by
      funext x
      ring
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
    show eLpNorm (fun _ : Vec n => -c N) 2 torusVolume ≤ eLpNorm (fun _ : Vec n => c N) 2 _
    rw [show (fun _ : Vec n => -c N) = -(fun _ : Vec n => c N) from rfl, eLpNorm_neg]
  have hzero : ∀ N, ∫ x, (v N x - c N) * ρ x ∂torusVolume = 0 := by
    intro N
    have hvρ : Integrable (fun x => v N x * ρ x) torusVolume :=
      (memLp_torus_of_continuous (hv N).continuous).integrable_mul hρ2
    simp only [sub_mul]
    rw [integral_sub hvρ (hρint.const_mul (c N)), integral_const_mul]
    simp only [c]
    field_simp
    ring
  have hgrad : ∀ N, ∇ (fun x => v N x - c N) = ∇ (v N) := by
    intro N
    funext x
    ext i
    rw [gradient_apply, gradient_apply, fderiv_sub_const]
  have hA := tendsto_integral_mul_mul_of_tendsto_torusL2Norm hρ_top hθ.2.2.1 hθ.2.2.1 hvc hvc
  have hB := tendsto_integral_mul_inner_of_tendsto_torusL2Norm hρ_top hθ.2.2.2.1
    hθ.2.2.2.1 h1 h1
  simp only [real_inner_self_eq_norm_sq] at hB
  have hA' : Tendsto (fun N => ∫ x, ρ x * (v N x - c N) * (v N x - c N) ∂torusVolume) atTop
      (𝓝 (∫ x, θ x ^ 2 * ρ x ∂torusVolume)) := by
    have e : (fun x => ρ x * θ x * θ x) = fun x => θ x ^ 2 * ρ x := funext fun x => by ring
    rw [show (∫ x, θ x ^ 2 * ρ x ∂torusVolume) = ∫ x, ρ x * θ x * θ x ∂torusVolume by rw [e]]
    exact hA
  have hB' : Tendsto (fun N => ∫ x, ‖∇ (v N) x‖ ^ 2 * ρ x ∂torusVolume) atTop
      (𝓝 (∫ x, ‖Dθ x‖ ^ 2 * ρ x ∂torusVolume)) := by
    simpa only [mul_comm (ρ _)] using hB
  refine le_of_tendsto_of_tendsto' hA' (tendsto_const_nhds.mul hB') fun N => ?_
  · have h := hsm lo hi ρ (fun x => v N x - c N) hlo hρm hρ
      (((hv N).sub contDiff_const).of_le (by simp)) (hzero N)
    rw [hgrad N] at h
    calc ∫ x, ρ x * (v N x - c N) * (v N x - c N) ∂torusVolume
        = ∫ x, (v N x - c N) ^ 2 * ρ x ∂torusVolume := by
          congr 1
          funext x
          ring
      _ ≤ _ := h

/-- **The anchored Poincaré inequality on `H¹`** (graph node `eq:anchored-poincare`,
l.1859–1893): for `m > 0` there is `C`, from `n` and `m` only, with
`‖f‖_{L²} ≤ C (‖Df‖_{L²} + ‖f‖_{L²(E)})` for every `f ∈ H¹(𝕋ⁿ)` and every measurable `E` with
`|E| ≥ m`. The `H¹` form of `exists_torusL2Norm_le_anchored` (`Torus/AnchoredPoincare`). Route:
the smooth form at the density lemma's approximants and the continuity of `eLpNorm`
(`Torus/H1Limits`) for `torusVolume` and for `torusVolume.restrict E` (`eLpNorm_mono_measure`). -/
theorem exists_torusL2Norm_le_anchored_h1 {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ≥0, ∀ (f : Vec n → ℝ) (Df : Vec n → Vec n), IsPeriodicH1With f Df →
      ∀ E : Set (Vec n), MeasurableSet E → ENNReal.ofReal m ≤ torusVolume E →
        torusL2Norm f ≤ C * (torusL2Norm Df + eLpNorm f 2 (torusVolume.restrict E)) := by
  obtain ⟨C, hsm⟩ := exists_torusL2Norm_le_anchored (n := n) hm
  refine ⟨C, fun f Df hf E hE hmE => ?_⟩
  obtain ⟨v, hv, -, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hf
  obtain ⟨h0, h1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  have h0E : Tendsto (fun N => eLpNorm (fun x => v N x - f x) 2 (torusVolume.restrict E)) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun N => eLpNorm_mono_measure _ Measure.restrict_le_self
  have hA := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h0
  have hB := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h1
  have hC := tendsto_eLpNorm_of_tendsto_eLpNorm_sub one_le_two h0E
  exact le_of_tendsto_of_tendsto' hA
    (ENNReal.Tendsto.const_mul (hB.add hC) (Or.inr ENNReal.coe_ne_top))
    fun N => hsm (v N) ((hv N).of_le (by simp)) E hE hmE

end StationaryKFP
