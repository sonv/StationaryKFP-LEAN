/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Torus.H1Density
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.WeakIntegrationByParts
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Lattice
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Calculus.Coordinates
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The `H¹` product rule and the `H¹` transport pairing

The source is `main-ndim-projection.tex` at commit `1f1676f`. The module proves the external
input `ext:sobolev-product-rule-H1` (l.2068–2069), both clauses of its conclusion, by
density in both factors (ruling R6): for `f, g ∈ H¹(𝕋ⁿ)`, `f g ∈ W^{1,1}(𝕋ⁿ)` with
weak gradient `f Dg + g Df` on `ℝⁿ`, and `∫ V·(f Dg + g Df) = −∫ (∇·V) f g` for smooth periodic
`V`. The `ℝⁿ` integrals against a test function reduce by periodicity to finitely many cell
integrals (`exists_finset_integral_mul_eq_sum`). It also proves the two `H¹` transport facts
for Theorem 1.4 (no graph node of their own): the antisymmetry of `b·∇ₓ` on `H¹` (l.672) and
`b·∇ₓu₀ = 0` in `H⁻¹` with the first integral in the density slot (l.4727–4732), which
`weakTransport_eq_zero_of_isFirstIntegral` (test slot) does not give.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Shared private helpers -/

/-- A smooth periodic flow is essentially bounded. -/
private theorem memLp_top_flow {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : MemLp b ⊤ torusVolume :=
  hb_per.memLp_top hb.continuous

/-- A smooth periodic function is an `H¹` pair with its classical gradient. -/
private theorem isPeriodicH1With_of_contDiff {v : Vec n → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_per : IsPeriodic v) : IsPeriodicH1With v (∇ v) :=
  isPeriodicH1With_gradient (hv.of_le (by simp)) hv_per

/-- The inner product of two `L²` vector fields is integrable on the cell. -/
private theorem integrable_inner_of_memLp {F G : Vec n → Vec n} (hF : MemLp F 2 torusVolume)
    (hG : MemLp G 2 torusVolume) : Integrable (fun x => ⟪F x, G x⟫) torusVolume := by
  have h : Integrable (fun x => ‖F x‖ * ‖G x‖) torusVolume := hF.norm.integrable_mul hG.norm
  refine h.mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- A continuous periodic function is essentially bounded. -/
private theorem memLp_top_of_continuous_periodic {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : Continuous f) (hf_per : IsPeriodic f) : MemLp f ⊤ torusVolume :=
  hf_per.memLp_top hf

/-! ### Private helpers for the product rule -/

/-- The product rule for gradients of `C¹` functions. -/
private theorem gradient_mul_eq {v w : Vec n → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (x : Vec n) : ∇ (fun y => v y * w y) x = v x • ∇ w x + w x • ∇ v x := by
  have hvd : DifferentiableAt ℝ v x := (hv.differentiable one_ne_zero) x
  have hwd : DifferentiableAt ℝ w x := (hw.differentiable one_ne_zero) x
  ext i
  rw [show (fun y => v y * w y) = v * w from rfl, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, gradient_apply, gradient_apply, gradient_apply, fderiv_mul hvd hwd]
  simp

/-- The `i`-th coordinate of an `L²`-convergent sequence of fields converges in `L²`. -/
private theorem tendsto_torusL2Norm_coord {F : ℕ → Vec n → Vec n} {F₀ : Vec n → Vec n}
    (hF : ∀ N, MemLp (F N) 2 torusVolume) (hF₀ : MemLp F₀ 2 torusVolume)
    (h : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0)) (i : Fin n) :
    Tendsto (fun N => torusL2Norm (fun x => F N x i - F₀ x i)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun N => eLpNorm_mono ?_ fun x => ?_
  · exact (((hF N).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).sub
      (hF₀.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i))).aestronglyMeasurable
  · simpa using PiLp.norm_apply_le (F N x - F₀ x) i

/-- Distributional convergence on `ℝⁿ` of products of periodic functions that converge in
`L²(𝕋ⁿ)`: periodicity reduces the integral against a compactly supported weight to finitely many
cell integrals (`exists_finset_integral_mul_eq_sum`). -/
private theorem tendsto_integral_mul_mul_of_hasCompactSupport {a : Vec n → ℝ}
    (ha : Continuous a) (ha_supp : HasCompactSupport a) {f g : ℕ → Vec n → ℝ}
    {f₀ g₀ : Vec n → ℝ} (hf_per : ∀ N, IsPeriodic (f N)) (hg_per : ∀ N, IsPeriodic (g N))
    (hf₀_per : IsPeriodic f₀) (hg₀_per : IsPeriodic g₀) (hfL : ∀ N, MemLp (f N) 2 torusVolume)
    (hgL : ∀ N, MemLp (g N) 2 torusVolume) (hf₀ : MemLp f₀ 2 torusVolume)
    (hg₀ : MemLp g₀ 2 torusVolume)
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0))
    (hg : Tendsto (fun N => torusL2Norm (fun x => g N x - g₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, a x * (f N x * g N x)) atTop (𝓝 (∫ x, a x * (f₀ x * g₀ x))) := by
  obtain ⟨B, hB⟩ := exists_finset_integral_mul_eq_sum ha ha_supp
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support ha_supp
  have hprod : ∀ {p q : Vec n → ℝ}, IsPeriodic p → IsPeriodic q → MemLp p 2 torusVolume →
      MemLp q 2 torusVolume → ∫ x, a x * (p x * q x) =
        ∑ z ∈ B, ∫ x, a (x + latticeVec z) * (p x * q x) ∂torusVolume := by
    intro p q hp hq hpL hqL
    exact hB (fun x => p x * q x) (fun z x => by simp only [hp z x, hq z x])
      (integrableOn_cell_iff.2 (hpL.integrable_mul hqL))
  simp only [hprod (hf_per _) (hg_per _) (hfL _) (hgL _), hprod hf₀_per hg₀_per hf₀ hg₀]
  refine tendsto_finsetSum _ fun z _ => ?_
  have hz : MemLp (fun x => a (x + latticeVec z)) ⊤ torusVolume :=
    memLp_top_of_bound (ha.comp (continuous_id.add continuous_const)).aestronglyMeasurable C
      (ae_of_all _ fun x => hC _)
  have h := tendsto_integral_mul_mul_of_tendsto_torusL2Norm hz hf₀ hg₀ hf hg
  simpa only [mul_assoc] using h

/-- `a ⟪V, G⟫` is integrable for `a, G ∈ L²` and a bounded field `V`. -/
private theorem integrable_mul_inner_of_memLp {a : Vec n → ℝ} (ha : MemLp a 2 torusVolume)
    {V : Vec n → Vec n} (hV : MemLp V ⊤ torusVolume) {G : Vec n → Vec n}
    (hG : MemLp G 2 torusVolume) : Integrable (fun x => a x * ⟪V x, G x⟫) torusVolume := by
  refine (integrable_inner_of_memLp (ha.smul hV) hG).congr (ae_of_all _ fun x => ?_)
  simp [real_inner_smul_left]

/-- A periodic function with an `L¹` product on the cell, times a compactly supported continuous
weight, is integrable on `ℝⁿ`. -/
private theorem integrable_mul_of_hasCompactSupport {a F : Vec n → ℝ} (ha : Continuous a)
    (ha_supp : HasCompactSupport a) (hF : IsPeriodic F) (hFi : Integrable F torusVolume) :
    Integrable fun x => a x * F x := by
  have hl := locallyIntegrable_of_isPeriodic hF (integrableOn_cell_iff.2 hFi)
  simpa only [smul_eq_mul] using hl.integrable_smul_left_of_hasCompactSupport ha ha_supp

/-! ### The targets -/

/-- **The `H¹` product rule, second clause** (graph node `ext:sobolev-product-rule-H1`,
l.2068–2069): for `f, g ∈ H¹(𝕋ⁿ)` and a smooth `ℤⁿ`-periodic field `V`,
`∫_{𝕋ⁿ} V·(f Dg + g Df) = −∫_{𝕋ⁿ} (∇·V) f g`. It is the product form of
`integral_inner_mul_weakGradient` (which needs the test function in `L²`). Route: density in both
factors; for the density lemma's approximants it is `integral_inner_mul_weakGradient` with the
smooth periodic `v_N w_N`, and both sides converge (`Torus/H1Limits`: continuity of the weak
transport pairing with `b = V`, and scalar bilinear continuity with the bounded weight `∇·V`). -/
theorem integral_inner_mul_weakGradient_mul {V : Vec n → Vec n} (hV : ContDiff ℝ ∞ V)
    (hV_per : IsPeriodic V) {f g : Vec n → ℝ} {Df Dg : Vec n → Vec n}
    (hf : IsPeriodicH1With f Df) (hg : IsPeriodicH1With g Dg) :
    ∫ x, ⟪V x, f x • Dg x + g x • Df x⟫ ∂torusVolume =
      -∫ x, divergence V x * (f x * g x) ∂torusVolume := by
  obtain ⟨v, hv, hv_per, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hf
  obtain ⟨w, hw, hw_per, -, hw_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hg
  obtain ⟨hv0, hv1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  obtain ⟨hw0, hw1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hw_lim
  have hVtop : MemLp V ⊤ torusVolume := memLp_top_of_continuous_periodic hV.continuous hV_per
  have hsplit : ∀ {a c : Vec n → ℝ} {Da Dc : Vec n → Vec n}, MemLp a 2 torusVolume →
      MemLp Dc 2 torusVolume → MemLp c 2 torusVolume → MemLp Da 2 torusVolume →
      ∫ x, ⟪V x, a x • Dc x + c x • Da x⟫ ∂torusVolume =
        -weakTransport V a a Dc - weakTransport V c c Da := by
    intro a c Da Dc ha hDc hc hDa
    have h1 := integrable_mul_inner_of_memLp ha hVtop hDc
    have h2 := integrable_mul_inner_of_memLp hc hVtop hDa
    show _ = -(-∫ x, a x * ⟪V x, Dc x⟫ ∂torusVolume) - (-∫ x, c x * ⟪V x, Da x⟫ ∂torusVolume)
    rw [neg_neg, sub_neg_eq_add, ← integral_add h1 h2]
    congr 1
    funext x
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hvL : ∀ N, MemLp (v N) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (hv N).continuous
  have hwL : ∀ N, MemLp (w N) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (hw N).continuous
  have hgvL : ∀ N, MemLp (∇ (v N)) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (continuous_gradient ((hv N).of_le (by simp)))
  have hgwL : ∀ N, MemLp (∇ (w N)) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (continuous_gradient ((hw N).of_le (by simp)))
  have hsm : ∀ N, ∫ x, ⟪V x, v N x • ∇ (w N) x + w N x • ∇ (v N) x⟫ ∂torusVolume =
      -∫ x, divergence V x * (v N x * w N x) ∂torusVolume := by
    intro N
    have hvw : ContDiff ℝ ∞ (fun x => v N x * w N x) := (hv N).mul (hw N)
    have hvw_per : IsPeriodic (fun x => v N x * w N x) := fun z x => by
      simp only [hv_per N z x, hw_per N z x]
    have h := integral_inner_mul_weakGradient hV hV_per (isPeriodicH1With_of_contDiff hvw hvw_per)
    rw [show ∇ (fun x => v N x * w N x) = fun x => v N x • ∇ (w N) x + w N x • ∇ (v N) x from
      funext (gradient_mul_eq ((hv N).of_le (by simp)) ((hw N).of_le (by simp)))] at h
    exact h
  have hL : Tendsto (fun N => ∫ x, ⟪V x, v N x • ∇ (w N) x + w N x • ∇ (v N) x⟫ ∂torusVolume)
      atTop (𝓝 (∫ x, ⟪V x, f x • Dg x + g x • Df x⟫ ∂torusVolume)) := by
    simp only [fun N => hsplit (hvL N) (hgwL N) (hwL N) (hgvL N)]
    rw [hsplit hf.2.2.1 hg.2.2.2.1 hg.2.2.1 hf.2.2.2.1]
    exact (tendsto_weakTransport_of_tendsto_torusL2Norm hVtop hf.2.2.1 hg.2.2.2.1 hv0 hw1 v
      f).neg.sub (tendsto_weakTransport_of_tendsto_torusL2Norm hVtop hg.2.2.1 hf.2.2.2.1 hw0
        hv1 w g)
  have hdivV : MemLp (divergence V) ⊤ torusVolume :=
    memLp_top_of_continuous_periodic (continuous_divergence (hV.of_le (by simp)))
      (isPeriodic_divergence hV_per)
  have hR := (tendsto_integral_mul_mul_of_tendsto_torusL2Norm hdivV hf.2.2.1 hg.2.2.1 hv0
    hw0).neg
  simp only [mul_assoc] at hR
  simp only [hsm] at hL
  exact tendsto_nhds_unique hL hR

/-- **The `H¹` product rule, first clause** (graph node `ext:sobolev-product-rule-H1`,
l.2068–2069, used at l.2041–2044): for `f, g ∈ H¹(𝕋ⁿ)`, `f g ∈ W^{1,1}(𝕋ⁿ)` with
`∇(f g) = f Dg + g Df`: both are periodic and integrable on the cell, and `f Dg + g Df` is the weak
gradient of `f g` on `ℝⁿ` (`HasWeakGradient`, against every `φ ∈ C_c^∞(ℝⁿ)`). Route: Hölder on the
cell; for the weak gradient, the density lemma's approximants `v_N → f`, `w_N → g`, the smooth
product rule (`hasWeakGradient_gradient` for `v_N w_N`), and the limit of `∫_{ℝⁿ} (v_N w_N) ∂ᵢφ`
and of `∫_{ℝⁿ} φ (v_N ∂ᵢw_N + w_N ∂ᵢv_N)`: periodicity reduces each to finitely many cell
integrals (`exists_finset_integral_mul_eq_sum`, `Torus/Lattice`), which converge by `L¹`
convergence of the products on the cell. -/
theorem IsPeriodicH1With.hasWeakGradient_mul {f g : Vec n → ℝ} {Df Dg : Vec n → Vec n}
    (hf : IsPeriodicH1With f Df) (hg : IsPeriodicH1With g Dg) :
    IsPeriodic (fun x => f x * g x) ∧ IsPeriodic (fun x => f x • Dg x + g x • Df x) ∧
      Integrable (fun x => f x * g x) torusVolume ∧
      Integrable (fun x => f x • Dg x + g x • Df x) torusVolume ∧
      HasWeakGradient (fun x => f x * g x) (fun x => f x • Dg x + g x • Df x) := by
  have hper1 : IsPeriodic (fun x => f x * g x) := fun z x => by simp only [hf.1 z x, hg.1 z x]
  have hper2 : IsPeriodic (fun x => f x • Dg x + g x • Df x) := fun z x => by
    simp only [hf.1 z x, hg.1 z x, hf.2.1 z x, hg.2.1 z x]
  have hint1 : Integrable (fun x => f x * g x) torusVolume := hf.2.2.1.integrable_mul hg.2.2.1
  have hint2 : Integrable (fun x => f x • Dg x + g x • Df x) torusVolume :=
    (memLp_one_iff_integrable.1 (hf.2.2.1.smul hg.2.2.2.1)).add
      (memLp_one_iff_integrable.1 (hg.2.2.1.smul hf.2.2.2.1))
  refine ⟨hper1, hper2, hint1, hint2, fun φ hφ hφc => ?_⟩
  obtain ⟨v, hv, hv_per, -, hv_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hf
  obtain ⟨w, hw, hw_per, -, hw_lim⟩ := IsPeriodicH1With.exists_tendsto_h1Norm_sub hg
  obtain ⟨hv0, hv1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hv_lim
  obtain ⟨hw0, hw1⟩ := tendsto_torusL2Norm_of_tendsto_h1Norm hw_lim
  have hvL : ∀ N, MemLp (v N) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (hv N).continuous
  have hwL : ∀ N, MemLp (w N) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (hw N).continuous
  have hgvL : ∀ N, MemLp (∇ (v N)) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (continuous_gradient ((hv N).of_le (by simp)))
  have hgwL : ∀ N, MemLp (∇ (w N)) 2 torusVolume := fun N =>
    memLp_torus_of_continuous (continuous_gradient ((hw N).of_le (by simp)))
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hgφ : Continuous (∇ φ) := continuous_gradient hφ1
  have hcs : HasCompactSupport (∇ φ) :=
    (hφc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _)
  have hI1 : Integrable (fun x => (f x * g x) • ∇ φ x) :=
    (locallyIntegrable_of_isPeriodic hper1
      (integrableOn_cell_iff.2 hint1)).integrable_smul_right_of_hasCompactSupport hgφ hcs
  have hI2 : Integrable (fun x => φ x • (f x • Dg x + g x • Df x)) :=
    (locallyIntegrable_of_isPeriodic hper2
      (integrableOn_cell_iff.2 hint2)).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  refine PiLp.ext fun i => ?_
  rw [PiLp.neg_apply, integral_apply_coord hI1 i, integral_apply_coord hI2 i]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  -- the weights
  have ha : Continuous fun x => (∇ φ x) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hgφ
  have ha_supp : HasCompactSupport fun x => (∇ φ x) i :=
    hcs.comp_left (g := fun V : Vec n => V i) rfl
  -- coordinates of the gradients
  have hcoord : ∀ {F : Vec n → Vec n}, IsPeriodic F → IsPeriodic fun x => F x i := fun hF z x => by
    simp only [hF z x]
  have hcoordL : ∀ {F : Vec n → Vec n}, MemLp F 2 torusVolume → MemLp (fun x => F x i) 2
      torusVolume := fun hF => hF.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  -- the smooth identity, coordinate `i`
  have hsm : ∀ N, ∫ x, (∇ φ x) i * (v N x * w N x) = -((∫ x, φ x * (v N x * (∇ (w N) x) i)) +
      ∫ x, φ x * (w N x * (∇ (v N) x) i)) := by
    intro N
    have hvw : ContDiff ℝ 1 (fun x => v N x * w N x) := ((hv N).mul (hw N)).of_le (by simp)
    have h := hasWeakGradient_gradient hvw φ hφ hφc
    rw [show ∇ (fun x => v N x * w N x) = fun x => v N x • ∇ (w N) x + w N x • ∇ (v N) x from
      funext (gradient_mul_eq ((hv N).of_le (by simp)) ((hw N).of_le (by simp)))] at h
    have hJ1 : Integrable (fun x => (v N x * w N x) • ∇ φ x) :=
      ((hv N).continuous.mul (hw N).continuous).smul hgφ |>.integrable_of_hasCompactSupport
        (hcs.smul_left (f := fun x => v N x * w N x))
    have hJ2 : Integrable (fun x => φ x • (v N x • ∇ (w N) x + w N x • ∇ (v N) x)) :=
      (hφ.continuous.smul (((hv N).continuous.smul (continuous_gradient ((hw N).of_le
        (by simp)))).add ((hw N).continuous.smul (continuous_gradient ((hv N).of_le
          (by simp)))))).integrable_of_hasCompactSupport hφc.smul_right
    have hc := congrArg (fun V : Vec n => V i) h
    simp only [PiLp.neg_apply] at hc
    rw [integral_apply_coord hJ1 i, integral_apply_coord hJ2 i] at hc
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hc
    have hK1 : Integrable fun x => φ x * (v N x * (∇ (w N) x) i) :=
      (hφ.continuous.mul ((hv N).continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_gradient ((hw N).of_le (by simp)))))).integrable_of_hasCompactSupport
          hφc.mul_right
    have hK2 : Integrable fun x => φ x * (w N x * (∇ (v N) x) i) :=
      (hφ.continuous.mul ((hw N).continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_gradient ((hv N).of_le (by simp)))))).integrable_of_hasCompactSupport
          hφc.mul_right
    rw [← integral_add hK1 hK2]
    calc ∫ x, (∇ φ x) i * (v N x * w N x) = ∫ x, v N x * w N x * (∇ φ x) i := by
          congr 1
          funext x
          ring
      _ = -∫ x, φ x * (v N x * (∇ (w N) x) i + w N x * (∇ (v N) x) i) := hc
      _ = _ := by
          congr 2
          funext x
          ring
  -- the limits
  have hL := tendsto_integral_mul_mul_of_hasCompactSupport ha ha_supp hv_per hw_per hf.1 hg.1 hvL
    hwL hf.2.2.1 hg.2.2.1 hv0 hw0
  have hR1 := tendsto_integral_mul_mul_of_hasCompactSupport hφ.continuous hφc hv_per
    (fun N => hcoord (isPeriodic_gradient (hw_per N))) hf.1 (hcoord hg.2.1) hvL
    (fun N => hcoordL (hgwL N)) hf.2.2.1 (hcoordL hg.2.2.2.1) hv0
    (tendsto_torusL2Norm_coord hgwL hg.2.2.2.1 hw1 i)
  have hR2 := tendsto_integral_mul_mul_of_hasCompactSupport hφ.continuous hφc hw_per
    (fun N => hcoord (isPeriodic_gradient (hv_per N))) hg.1 (hcoord hf.2.1) hwL
    (fun N => hcoordL (hgvL N)) hg.2.2.1 (hcoordL hf.2.2.2.1) hw0
    (tendsto_torusL2Norm_coord hgvL hf.2.2.2.1 hv1 i)
  simp only [hsm] at hL
  have hlim := tendsto_nhds_unique hL (hR1.add hR2).neg
  have hK1 : Integrable fun x => φ x * (f x * Dg x i) :=
    integrable_mul_of_hasCompactSupport hφ.continuous hφc (fun z x => by
      simp only [hf.1 z x, hg.2.1 z x]) (hf.2.2.1.integrable_mul (hcoordL hg.2.2.2.1))
  have hK2 : Integrable fun x => φ x * (g x * Df x i) :=
    integrable_mul_of_hasCompactSupport hφ.continuous hφc (fun z x => by
      simp only [hg.1 z x, hf.2.1 z x]) (hg.2.2.1.integrable_mul (hcoordL hf.2.2.2.1))
  calc ∫ x, f x * g x * (∇ φ x) i = ∫ x, (∇ φ x) i * (f x * g x) := by
        congr 1
        funext x
        ring
    _ = -((∫ x, φ x * (f x * Dg x i)) + ∫ x, φ x * (g x * Df x i)) := hlim
    _ = -∫ x, φ x * (f x * Dg x i + g x * Df x i) := by
        rw [← integral_add hK1 hK2]
        congr 2
        funext x
        ring

/-- **The transport pairing on `H¹`** (infrastructure for Theorem 1.4, no graph node of its own;
the antisymmetry of `b·∇ₓ` behind `eq:weak-operators`, "The first identity uses `∇ₓ·b = 0`",
l.672): for a smooth periodic divergence-free `b` and `w, φ ∈ H¹(𝕋ⁿ)`,
`⟨b·∇ₓw, φ⟩ = −∫ w b·Dφ = ∫ φ b·Dw`. Route: `integral_inner_mul_weakGradient_mul` (the second
clause of the product rule) with `V = b`, and `∇·b = 0`. -/
theorem weakTransport_eq_integral_mul_inner {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {w φ : Vec n → ℝ}
    {Dw Dφ : Vec n → Vec n} (hw : IsPeriodicH1With w Dw) (hφ : IsPeriodicH1With φ Dφ) :
    weakTransport b w φ Dφ = ∫ x, φ x * ⟪b x, Dw x⟫ ∂torusVolume := by
  have h := integral_inner_mul_weakGradient_mul hb hb_per hw hφ
  simp only [hb_div, zero_mul, integral_zero, neg_zero] at h
  have hbtop := memLp_top_flow hb hb_per
  have h1 := integrable_mul_inner_of_memLp hw.2.2.1 hbtop hφ.2.2.2.1
  have h2 := integrable_mul_inner_of_memLp hφ.2.2.1 hbtop hw.2.2.2.1
  have e : ∫ x, ⟪b x, w x • Dφ x + φ x • Dw x⟫ ∂torusVolume =
      ∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume + ∫ x, φ x * ⟪b x, Dw x⟫ ∂torusVolume := by
    rw [← integral_add h1 h2]
    congr 1
    funext x
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  show -∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume = _
  linarith

/-- **`b·∇ₓu₀ = 0` in `H⁻¹`** (infrastructure for Theorem 1.4, no graph node of its own; Step 1 of
the proof of `thm:limit-corrector-rate`, l.4727–4732): for a smooth periodic divergence-free `b`
and a first integral `(w, Dw)` (`IsFirstIntegral`, `eq:first-integral-space`),
`⟨b·∇ₓw, φ⟩ = 0` for every `φ ∈ H¹(𝕋ⁿ)`. The first integral is in the *density* slot (hence
`_left`, as in `weakTransport_sub_left`); `weakTransport_eq_zero_of_isFirstIntegral`
(`Macroscopic/FirstIntegralTest`) has it in the test slot and does not give this. Route: the
previous target, and `⟪b, Dw⟫ = 0` a.e. on `ℝⁿ`, hence on the cell. -/
theorem IsFirstIntegral.weakTransport_left_eq_zero {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {w : Vec n → ℝ}
    {Dw : Vec n → Vec n} (hw : IsFirstIntegral b w Dw) {φ : Vec n → ℝ} {Dφ : Vec n → Vec n}
    (hφ : IsPeriodicH1With φ Dφ) : weakTransport b w φ Dφ = 0 := by
  rw [weakTransport_eq_integral_mul_inner hb hb_per hb_div hw.1 hφ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae hw.2] with x hx
  simp [hx]

end StationaryKFP
