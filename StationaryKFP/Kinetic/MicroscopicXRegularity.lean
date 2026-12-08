/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import StationaryKFP.Approximation.Projection
import StationaryKFP.Approximation.ProjectionSplit
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Kinetic.GaussianPoincare
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SourceTerm
import StationaryKFP.Kinetic.XRegularityBeforeProjection
import StationaryKFP.Torus.H1

/-!
# Microscopic `x`-regularity with a gain of `ε`

The second half of Step 5 ("Absorbing and projecting") of the proof of
`lem:smooth-microscopic-x-regularity` in `main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, l.2741–2806), and the lemma
`lem:smooth-microscopic-x-regularity` itself (statement l.2486–2507). Let `b` be a smooth
`ℤⁿ`-periodic flow, let `h, R ∈ 𝒮_M` satisfy the first equation `𝒯h − ε⁻¹ Lh = −εR` of
`eq:stationary-pair-hypotheses` (l.2101–2108) and `Π R = 0`, and split `h = q + r` with `q = Π h`
and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125). In Lean, `q` is
`fun p => maxwellianProjection h p.1` and `r` is `fun p => h p - maxwellianProjection h p.1`; the
mass condition of the pair hypotheses is not used.

- (a) `maxwellianProjection_positionPartial_sub_maxwellianProjection`:
  `Π (∂_{x_k} r) = ∂_{x_k} Π r = 0` (l.2741–2748);
- (b) `gradient_positionPartial_sub_maxwellianProjection`: `∇_y ∂_{x_k} r = ∇_y ∂_{x_k} h`, i.e.
  `∇_y∇_x h = ∇_y∇_x r` componentwise (l.2756–2764);
- (c) `sqrt_sum_integral_positionPartial_sub_maxwellianProjection_sq_le`:
  `‖∇_x r‖_𝓗 ≤ C ‖∇_y∇_x r‖_𝓗 = C ‖∇_y∇_x h‖_𝓗`, with `C = 1` (l.2749–2774);
- (d) `sum_integral_positionPartial_sq_eq_add`: `‖∇_x h‖²_𝓗 = ‖∇_x q‖²_{L²} + ‖∇_x r‖²_𝓗`, and
  (d') `gradient_sub_maxwellianProjection`: `∇_y h = ∇_y r` (l.2775–2784);
- (e) `sum_integral_positionPartial_sub_maxwellianProjection_sq_le_mul`: the bound
  `‖∇_x r‖²_𝓗 ≤ C_b ε (‖∇_x q‖²_{L²} + ‖∇_x r‖²_𝓗 + ‖∇_y r‖²_𝓗 + ‖h‖²_𝓗) + C_b ε⁴ ‖∇_x R‖²_𝓗`
  before the second decrease of `ε_b` (l.2785–2803);
- (f) `sum_integral_positionPartial_sub_maxwellianProjection_sq_le`: the lemma,
  `eq:microscopic-x-regularity` (statement l.2486–2507, the second decrease l.2804–2806),
  `‖∇_x r‖²_𝓗 ≤ C_b ε (‖∇_x q‖²_{L²} + ‖∇_y r‖²_𝓗 + ‖h‖²_𝓗) + C_b ε⁴ ‖∇_x R‖²_𝓗`.

The `𝓗`-norms are integrals over `gaussianPhaseMeasure = M(y) dx dy`: `‖f‖²_𝓗 = ∫ f²`,
`‖∇_y f‖²_𝓗 = ∫ |∇_y f|²`, `‖∇_x f‖²_𝓗 = Σ_k ∫ (∂_k f)²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`,
where `h_k = ∂_{x_k} h` (`positionPartial k h`); an unsquared norm is the square root of the
squared one. Since `q` depends on `x` alone, `‖∇_x q‖²_{L²} = ∫_{𝕋ⁿ} |∇ Π h|²`.

*Proof.* (a) is `Π (∂_k f) = ∂_k Π f = 0` for `f = r ∈ 𝒮_M` (`MemSM.sub_maxwellianProjection_fst`)
with `Π r = 0` (`maxwellianProjection_sub_maxwellianProjection`, graph node
`sec:approximation#Pi-orthogonal`), i.e. `maxwellianProjection_positionPartial_eq_zero`. For (b),
`∂_k r = h_k − ∂_k q` with `∂_k q = Π h_k` a function of `x` alone
(`positionPartial_sub_maxwellianProjection_fst`), and subtracting a constant does not change the
gradient in `y`. For (c), (a) lets the Gaussian Poincaré inequality `eq:gaussian-poincare`
(l.2205–2212, `integral_sq_le_integral_norm_gradient_sq`, graph node `eq:gaussian-poincare`)
apply to `∂_k r ∈ 𝒮_M`, and `‖∇_y ∂_k r‖_𝓗 = ‖∇_y h_k‖_𝓗`
(`integral_norm_gradient_positionPartial_sub_sq`); summing over `k` gives (c). For (d), write
`h_k = Π h_k + (h_k − Π h_k)` with `h_k − Π h_k = ∂_k r`. The cross term vanishes, since
`(I − Π) h_k` is orthogonal in `𝓗` to the functions of `x` in `L²(𝕋ⁿ)`
(`integral_sub_maxwellianProjection_mul`, graph node `sec:approximation#Pi-orthogonal`), and
`Π h_k` is continuous, hence in `L²(𝕋ⁿ)` (`memLp_torus_of_continuous`). Further
`‖Π h_k‖_𝓗 = ‖Π h_k‖_{L²}` (`integral_fun_fst_gaussianPhaseMeasure`), and
`Σ_k (Π h_k)² = |∇ Π h|²`, because `Π` commutes with `∂_{x_k}` on `𝒮_M`
(`MemSM.fderiv_maxwellianProjection_apply`). (d') holds for every `h`.
For (e), insert (c) squared, (d) and (d') into `eq:x-regularity-before-projection`
(`inv_two_mul_sum_integral_norm_gradient_positionPartial_sq_le`, graph node
`lem:smooth-microscopic-x-regularity#first-absorption`):
`‖∇_x r‖²_𝓗 ≤ ‖∇_y∇_x h‖²_𝓗 ≤ 2ε (C_b (‖∇_x h‖²_𝓗 + ‖∇_y h‖²_𝓗 + ‖h‖²_𝓗) + C_b ε³ ‖∇_x R‖²_𝓗)`,
so (e) holds with the constant `2 C_b` and the same `ε_b`. For (f), decrease `ε_b` once more, to
`min ε_b (2 C_b + 1)⁻¹`, so that `C_b ε ≤ 1/2`, absorb `C_b ε ‖∇_x r‖²_𝓗 ≤ ½ ‖∇_x r‖²_𝓗` into the
left side and double; the constant is `2 C_b`.

The constants `C_b` and `ε_b` depend only on `n` and `b`: they are chosen before `ε`, `h` and `R`,
as the convention of l.641–643 requires.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## Auxiliary facts -/

/-- A function of `𝒮_M` belongs to `𝓗 = L²(M(y) dx dy)`. -/
private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- **Pythagoras for the split `f = Π f + (I − Π) f`**: `‖f‖²_𝓗 = ‖Π f‖²_{L²} + ‖(I − Π) f‖²_𝓗`
for `f ∈ 𝓗` with `Π f ∈ L²(𝕋ⁿ)`. -/
private theorem integral_sq_eq_integral_maxwellianProjection_sq_add {f : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 gaussianPhaseMeasure) (ha : MemLp (maxwellianProjection f) 2 torusVolume) :
    ∫ p, f p ^ 2 ∂gaussianPhaseMeasure =
      ∫ x, maxwellianProjection f x ^ 2 ∂torusVolume
        + ∫ p, (f p - maxwellianProjection f p.1) ^ 2 ∂gaussianPhaseMeasure := by
  have hq : MemLp (fun p => maxwellianProjection f p.1) 2 gaussianPhaseMeasure :=
    memLp_maxwellianProjection hf
  have hr : MemLp (fun p => f p - maxwellianProjection f p.1) 2 gaussianPhaseMeasure :=
    hf.sub hq
  have iq : Integrable (fun p => maxwellianProjection f p.1 ^ 2) gaussianPhaseMeasure :=
    hq.integrable_sq
  have ir : Integrable (fun p => (f p - maxwellianProjection f p.1) ^ 2) gaussianPhaseMeasure :=
    hr.integrable_sq
  have irq : Integrable (fun p => 2 * ((f p - maxwellianProjection f p.1)
      * maxwellianProjection f p.1)) gaussianPhaseMeasure :=
    (hr.integrable_mul hq).const_mul 2
  have iqr : Integrable (fun p => maxwellianProjection f p.1 ^ 2
      + 2 * ((f p - maxwellianProjection f p.1) * maxwellianProjection f p.1))
      gaussianPhaseMeasure :=
    iq.add irq
  have hsplit : (fun p => f p ^ 2) = fun p =>
      maxwellianProjection f p.1 ^ 2
        + 2 * ((f p - maxwellianProjection f p.1) * maxwellianProjection f p.1)
        + (f p - maxwellianProjection f p.1) ^ 2 := by
    funext p
    ring
  rw [hsplit, integral_add iqr ir, integral_add iq irq, integral_const_mul,
    integral_sub_maxwellianProjection_mul hf ha, mul_zero, add_zero,
    integral_fun_fst_gaussianPhaseMeasure fun x => maxwellianProjection f x ^ 2]

/-! ## The projection of `∂_{x_k} r` and the Poincaré bound -/

/-- **`Π (∂_{x_k} r) = ∂_{x_k} Π r = 0`** (graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, part (a): l.2741–2748 of
`main-ndim-projection.tex`): for `h ∈ 𝒮_M` and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125),
`Π r = 0` and `M(y)` does not depend on `x`, so the projection of `∂_{x_k} r` vanishes. -/
theorem maxwellianProjection_positionPartial_sub_maxwellianProjection
    {h : Vec n × Vec n → ℝ} (hh : MemSM h) (k : Fin n) (x : Vec n) :
    maxwellianProjection (positionPartial k (fun p => h p - maxwellianProjection h p.1)) x =
      0 :=
  maxwellianProjection_positionPartial_eq_zero hh.sub_maxwellianProjection_fst
    (maxwellianProjection_sub_maxwellianProjection h) k x

/-- **`∇_y∇_x h = ∇_y∇_x r`, componentwise in `k`** (graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, part (b): l.2756–2764 of
`main-ndim-projection.tex`): for `h ∈ 𝒮_M`, `h = q + r` with `q = Π h` independent of `y`
(`eq:flux-defect`, l.2117–2125), so `∇_y ∂_{x_k} r = ∇_y ∂_{x_k} h`. -/
theorem gradient_positionPartial_sub_maxwellianProjection {h : Vec n × Vec n → ℝ}
    (hh : MemSM h) (k : Fin n) (p : Vec n × Vec n) :
    ∇ (fun y => positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) (p.1, y))
        p.2 =
      ∇ (fun y => positionPartial k h (p.1, y)) p.2 := by
  simp only [positionPartial_sub_maxwellianProjection_fst hh k, gradient, fderiv_sub_const]

/-- **`‖∇_x r‖_𝓗 ≤ C ‖∇_y∇_x r‖_𝓗 = C ‖∇_y∇_x h‖_𝓗`, with `C = 1`** (graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, part (c): l.2749–2774 of
`main-ndim-projection.tex`): for `h ∈ 𝒮_M` and `r = (I − Π) h` (`eq:flux-defect`,
l.2117–2125), the Gaussian Poincaré inequality `eq:gaussian-poincare` (l.2205–2212) applies to
each `∂_{x_k} r`, whose projection vanishes, and `∇_y ∂_{x_k} r = ∇_y ∂_{x_k} h`. Here
`‖∇_x r‖²_𝓗 = Σ_k ∫ (∂_k r)²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y ∂_k h|²`. -/
theorem sqrt_sum_integral_positionPartial_sub_maxwellianProjection_sq_le
    {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    Real.sqrt (∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
        ∂gaussianPhaseMeasure) ≤
      Real.sqrt (∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
        ∂gaussianPhaseMeasure) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  rw [← integral_norm_gradient_positionPartial_sub_sq hh k]
  exact integral_sq_le_integral_norm_gradient_sq
    (memSM_positionPartial hh.sub_maxwellianProjection_fst k)
    (ae_of_all _ (maxwellianProjection_positionPartial_sub_maxwellianProjection hh k))

/-! ## The change of variables from `h` to `(q, r)` -/

/-- **`‖∇_x h‖²_𝓗 = ‖∇_x q‖²_{L²} + ‖∇_x r‖²_𝓗`** (graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, part (d): the first identity of
l.2775–2784 of `main-ndim-projection.tex`): for `h ∈ 𝒮_M`, `q = Π h` and `r = (I − Π) h`
(`eq:flux-defect`, l.2117–2125), by the orthogonality of `Π` applied to
`∂_{x_k} h = ∂_{x_k} q + ∂_{x_k} r`. Here `‖∇_x h‖²_𝓗 = Σ_k ∫ (∂_k h)²`,
`‖∇_x r‖²_𝓗 = Σ_k ∫ (∂_k r)²`, and `‖∇_x q‖²_{L²} = ∫_{𝕋ⁿ} |∇ Π h|²` since `q` depends on `x`
alone. -/
theorem sum_integral_positionPartial_sq_eq_add {h : Vec n × Vec n → ℝ} (hh : MemSM h) :
    ∑ k, ∫ p, positionPartial k h p ^ 2 ∂gaussianPhaseMeasure =
      ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume
        + ∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
          ∂gaussianPhaseMeasure := by
  have ha : ∀ k : Fin n, MemLp (maxwellianProjection (positionPartial k h)) 2 torusVolume :=
    fun k => memLp_torus_of_continuous
      (memSM_positionPartial hh k).contDiff_maxwellianProjection.continuous
  have hgrad : ∀ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 =
      ∑ k, maxwellianProjection (positionPartial k h) x ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gradient_apply, hh.fderiv_maxwellianProjection_apply]
  simp only [positionPartial_sub_maxwellianProjection_fst hh, hgrad]
  rw [integral_finsetSum Finset.univ fun k _ => (ha k).integrable_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => integral_sq_eq_integral_maxwellianProjection_sq_add
    (memLp_of_memSM (memSM_positionPartial hh k)) (ha k)

/-- **`∇_y h = ∇_y r`** (graph node `lem:smooth-microscopic-x-regularity#second-absorption`,
part (d'): the second identity of l.2775–2784 of `main-ndim-projection.tex`): `r = h − q` with
`q = Π h` independent of `y` (`eq:flux-defect`, l.2117–2125). It holds for every `h`. -/
theorem gradient_sub_maxwellianProjection (h : Vec n × Vec n → ℝ) (p : Vec n × Vec n) :
    ∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2 =
      ∇ (fun y => h (p.1, y)) p.2 := by
  simp only [gradient, fderiv_sub_const]

/-! ## The two absorptions -/

/-- **The bound before the second `ε_b` decrease** (graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, part (e): l.2785–2803 of
`main-ndim-projection.tex`): there are constants `C_b ≥ 0` and `ε_b > 0`, depending only on `n`
and `b`, such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` with `𝒯h − ε⁻¹ Lh = −εR` and
`Π R = 0` (the hypotheses of `eq:stationary-pair-hypotheses`, l.2101–2108, that the lemma uses),
with `q = Π h` and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125),
`‖∇_x r‖²_𝓗 ≤ C_b ε (‖∇_x q‖²_{L²} + ‖∇_x r‖²_𝓗 + ‖∇_y r‖²_𝓗 + ‖h‖²_𝓗) + C_b ε⁴ ‖∇_x R‖²_𝓗`.
It follows from `eq:x-regularity-before-projection` and the identities (c), (d) and (d'). -/
theorem sum_integral_positionPartial_sub_maxwellianProjection_sq_le_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εb : ℝ, 0 < εb ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        (∀ x, maxwellianProjection R x = 0) →
          ∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
              ∂gaussianPhaseMeasure ≤
            C * ε * (∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume
              + ∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
                  ∂gaussianPhaseMeasure
              + ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                  ∂gaussianPhaseMeasure
              + ∫ p, h p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 4 * ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure := by
  obtain ⟨C, hC0, εb, hεb, hC⟩ :=
    inv_two_mul_sum_integral_norm_gradient_positionPartial_sq_le hb hb_per
  refine ⟨2 * C, by positivity, εb, hεb, fun ε hε hεε h R hh hR heq hR0 => ?_⟩
  have h1 := hC ε hε hεε h R hh hR heq hR0
  rw [sum_integral_positionPartial_sq_eq_add hh] at h1
  have hS : 0 ≤ ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
      ∂gaussianPhaseMeasure :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have h2 := (Real.sqrt_le_sqrt_iff hS).1
    (sqrt_sum_integral_positionPartial_sub_maxwellianProjection_sq_le hh)
  simp only [gradient_sub_maxwellianProjection]
  set S := ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
    ∂gaussianPhaseMeasure
  set Xq := ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume
  set Xr := ∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
    ∂gaussianPhaseMeasure
  set Y := ∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure
  set H := ∫ p, h p ^ 2 ∂gaussianPhaseMeasure
  set ρ := ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure
  calc Xr ≤ S := h2
    _ = 2 * ε * ((2 * ε)⁻¹ * S) := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ 2 * ε * (C * (Xq + Xr + Y + H) + C * ε ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * C * ε * (Xq + Xr + Y + H) + 2 * C * ε ^ 4 * ρ := by ring

/-- **`eq:microscopic-x-regularity`, the lemma `lem:smooth-microscopic-x-regularity`** (statement
l.2486–2507 of `main-ndim-projection.tex`; graph node
`lem:smooth-microscopic-x-regularity#second-absorption`, part (f): the second `ε_b` decrease,
l.2804–2806): there are constants `C_b ≥ 0` and `ε_b > 0`, depending only on `n` and `b`, such
that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` with `𝒯h − ε⁻¹ Lh = −εR` and `Π R = 0` (the
hypotheses of `eq:stationary-pair-hypotheses`, l.2101–2108, that the lemma uses), with `q = Π h`
and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125),
`‖∇_x r‖²_𝓗 ≤ C_b ε (‖∇_x q‖²_{L²} + ‖∇_y r‖²_𝓗 + ‖h‖²_𝓗) + C_b ε⁴ ‖∇_x R‖²_𝓗`. After
decreasing `ε_b` so that `C_b ε ≤ 1/2`, the term `C_b ε ‖∇_x r‖²_𝓗` of the preceding bound is
absorbed into the left side. -/
theorem sum_integral_positionPartial_sub_maxwellianProjection_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εb : ℝ, 0 < εb ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        (∀ x, maxwellianProjection R x = 0) →
          ∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
              ∂gaussianPhaseMeasure ≤
            C * ε * (∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume
              + ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                  ∂gaussianPhaseMeasure
              + ∫ p, h p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 4 * ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure := by
  obtain ⟨C, hC0, εb, hεb, hC⟩ :=
    sum_integral_positionPartial_sub_maxwellianProjection_sq_le_mul hb hb_per
  refine ⟨2 * C, by positivity, min εb (2 * C + 1)⁻¹, lt_min hεb (by positivity),
    fun ε hε hεε h R hh hR heq hR0 => ?_⟩
  have h1 := hC ε hε (hεε.trans (min_le_left _ _)) h R hh hR heq hR0
  have hε2 : ε * (2 * C + 1) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right (hεε.trans (min_le_right _ _))
      (by positivity : (0 : ℝ) ≤ 2 * C + 1)
    rwa [inv_mul_cancel₀ (by positivity)] at h2
  set Xq := ∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume
  set Xr := ∑ k, ∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
    ∂gaussianPhaseMeasure
  set Yr := ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
    ∂gaussianPhaseMeasure
  set H := ∫ p, h p ^ 2 ∂gaussianPhaseMeasure
  set ρ := ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure
  have hXr : 0 ≤ Xr := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hCε : 2 * (C * ε) ≤ 1 := by linarith
  have hab : 2 * (C * ε) * Xr ≤ 1 * Xr := mul_le_mul_of_nonneg_right hCε hXr
  linarith

end StationaryKFP
