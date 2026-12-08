/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
import StationaryKFP.Approximation.Projection
import StationaryKFP.Approximation.ProjectionSplit
import StationaryKFP.Kinetic.GaussianPoincare
import StationaryKFP.Kinetic.MicroscopicEnergy
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Torus.H1

/-!
# The source term of the `x`-differentiated energy identity

Step 3 ("Source term") of the proof of `lem:smooth-microscopic-x-regularity` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:smooth-microscopic-x-regularity#source-term`, l.2576–2612; the lemma is stated at
l.2486–2507). The `x`-differentiated energy identity `eq:x-differentiated-energy` (l.2521–2557)
contains the source term `−ε Σ_k ⟨∂_k R, h_k⟩_𝓗`, where `h, R ∈ 𝒮_M` with `Π R = 0` and
`h_k = ∂_{x_k} h` (`positionPartial k h`). With `q = Π h` and `r = (I − Π) h` (`eq:flux-defect`,
l.2117–2125), the step shows that this term gains a power of `ε` because `Π R = 0`:

- (a) `maxwellianProjection_positionPartial_eq_zero`: `Π (∂_k f) = ∂_k Π f = 0` when `Π f = 0`,
  for `f = R` (l.2580) and `f = r` (l.2591);
- (b) `integral_positionPartial_mul_positionPartial_fun_fst_eq_zero` and
  (b') `integral_positionPartial_mul_positionPartial_eq`: `⟨∂_k R, ∂_k q⟩_𝓗 = 0` and
  `⟨∂_k R, h_k⟩_𝓗 = ⟨∂_k R, ∂_k r⟩_𝓗` (l.2582–2590);
- (c) `sqrt_integral_positionPartial_sub_maxwellianProjection_sq_le`:
  `‖∂_k r‖_𝓗 ≤ ‖∇_y ∂_k r‖_𝓗` (l.2591–2593);
- (d1) `mul_abs_sum_integral_positionPartial_mul_le_mul` and
  (d2) `mul_abs_sum_integral_positionPartial_mul_le`: the two inequalities of
  `eq:x-source-bound` (l.2594–2612),
  `ε |Σ_k ⟨∂_k R, h_k⟩_𝓗| ≤ C ε ‖∇_x R‖_𝓗 ‖∇_y∇_x h‖_𝓗 ≤ (8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗 + C ε³ ‖∇_x R‖²_𝓗`.

In Lean, `q` is `fun p => maxwellianProjection h p.1` and `r` is
`fun p => h p - maxwellianProjection h p.1`. The `𝓗`-pairings are integrals over
`gaussianPhaseMeasure = M(y) dx dy`: `⟨f, g⟩_𝓗 = ∫ f g`, `‖f‖²_𝓗 = ∫ f²` and
`‖∇_y f‖²_𝓗 = ∫ |∇_y f|²`; further `‖∇_x R‖²_𝓗 = Σ_k ‖∂_k R‖²_𝓗` and
`‖∇_y∇_x h‖²_𝓗 = Σ_k ‖∇_y h_k‖²_𝓗`, and an unsquared norm is the square root of the squared one.

*Proof.* On `𝒮_M`, `Π` commutes with `∂_{x_k}` (`MemSM.fderiv_maxwellianProjection_apply`):
this is the differentiation under the integral sign that the graph node calls routine, and it
gives (a). The derivative `∂_k q` is the continuous function `x ↦ D(Π h)(x) e_k` of the position
alone, hence it lies in `L²(𝕋ⁿ)`; by (a), `∂_k R = (I − Π) ∂_k R`, so (b) is the orthogonality of
`(I − Π) f` to the functions of `x` (`integral_sub_maxwellianProjection_mul`, graph node
`sec:approximation#Pi-orthogonal`). For (b'), the split `h_k = ∂_k q + ∂_k r` is the linearity of
the derivative, and all three pairings converge because `∂_k R`, `∂_k q` and `∂_k r` lie in
`𝒮_M ⊆ 𝓗`. Since `Π r = 0` (`maxwellianProjection_sub_maxwellianProjection`; the source derives
it from the idempotence of `Π`), (a) gives `Π (∂_k r) = 0`, and the Gaussian Poincaré
inequality `eq:gaussian-poincare` (`sqrt_integral_sq_le_sqrt_integral_norm_gradient_sq`, graph
node `eq:gaussian-poincare`, l.2205–2212) applies to `∂_k r ∈ 𝒮_M`; this is (c). For (d1) we use
(b'), the Cauchy–Schwarz inequality in `𝓗`, (c), the identity `‖∇_y ∂_k r‖_𝓗 = ‖∇_y h_k‖_𝓗`
(`∂_k q` does not depend on `y`; `integral_norm_gradient_sub_maxwellianProjection_sq`), and
finally the Cauchy–Schwarz inequality for the sum over `k`; the constant is `1`. Then (d2) is
(d1) and Young's inequality `C ε a b ≤ (8ε)⁻¹ b² + 2 C² ε³ a²`, valid for every `ε > 0`; the
constant is `2 C² = 2`.

The constants are absolute. They are chosen before `ε`, `h` and `R`, in accordance with the
convention of l.641–643 that `C_b` never depends on `ε`. Neither the flow `b` nor the stationary
equation enters, and the bounds hold for every `ε > 0`.
-/

public section

open MeasureTheory
open scoped Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## Auxiliary facts -/

/-- A function of `𝒮_M` belongs to `𝓗 = L²(M(y) dx dy)`. -/
private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- **Cauchy–Schwarz** in `L²`: `|∫ u w| ≤ (∫ u²)^{1/2} (∫ w²)^{1/2}` for real `u, w ∈ L²`. -/
private theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u w : α → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    |∫ a, u a * w a ∂μ| ≤ Real.sqrt (∫ a, u a ^ 2 ∂μ) * Real.sqrt (∫ a, w a ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := u) (g := w)
    Real.HolderConjugate.two_two (by simpa using hu) (by simpa using hw)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  calc |∫ a, u a * w a ∂μ| ≤ ∫ a, |u a * w a| ∂μ := abs_integral_le_integral_abs
    _ = ∫ a, |u a| * |w a| ∂μ := by simp only [abs_mul]
    _ ≤ _ := h

/-- **Young's inequality** with the weight `(8ε)⁻¹` (the second inequality of
`eq:x-source-bound`, l.2605–2610): `C ε a b ≤ (8ε)⁻¹ b² + 2 C² ε³ a²` for every `ε > 0`. -/
private theorem mul_mul_mul_le_inv_mul_sq_add {C ε a b : ℝ} (hε : 0 < ε) :
    C * ε * a * b ≤ (8 * ε)⁻¹ * b ^ 2 + 2 * C ^ 2 * ε ^ 3 * a ^ 2 := by
  have hc : (8 * ε)⁻¹ * (8 * ε) = 1 := inv_mul_cancel₀ (by positivity)
  have key : (8 * ε)⁻¹ * b ^ 2 + 2 * C ^ 2 * ε ^ 3 * a ^ 2 - C * ε * a * b =
      (8 * ε)⁻¹ * (b - 4 * C * ε ^ 2 * a) ^ 2 := by
    linear_combination (C * ε * a * b - 2 * C ^ 2 * ε ^ 3 * a ^ 2) * hc
  have : 0 ≤ (8 * ε)⁻¹ * (b - 4 * C * ε ^ 2 * a) ^ 2 := by positivity
  linarith

/-- `∂_k q = Π (∂_k h)` for `q = Π h`: the position derivative of `q` is the function `Π h_k` of
the position alone. -/
theorem positionPartial_maxwellianProjection_fst {h : Vec n × Vec n → ℝ}
    (hh : MemSM h) (k : Fin n) (p : Vec n × Vec n) :
    positionPartial k (fun p' => maxwellianProjection h p'.1) p =
      maxwellianProjection (positionPartial k h) p.1 :=
  hh.fderiv_maxwellianProjection_apply k p.1

/-- `∂_k r = h_k − Π (∂_k h)` for `r = (I − Π) h`, i.e. `∂_k r = h_k − ∂_k q`. -/
theorem positionPartial_sub_maxwellianProjection_fst {h : Vec n × Vec n → ℝ}
    (hh : MemSM h) (k : Fin n) (p : Vec n × Vec n) :
    positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p =
      positionPartial k h p - maxwellianProjection (positionPartial k h) p.1 := by
  have hd : DifferentiableAt ℝ (fun x' => h (x', p.2)) p.1 :=
    ((hh.1.differentiable (by simp)) (p.1, p.2)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hq : DifferentiableAt ℝ (maxwellianProjection h) p.1 :=
    (hh.hasFDerivAt_maxwellianProjection p.1).differentiableAt
  rw [← hh.fderiv_maxwellianProjection_apply k p.1]
  simp only [positionPartial]
  rw [fderiv_fun_sub hd hq, sub_apply]

/-- `‖∇_y ∂_k r‖²_𝓗 = ‖∇_y h_k‖²_𝓗`: `∂_k r = h_k − ∂_k q`, and `∂_k q` does not depend on
`y`. -/
theorem integral_norm_gradient_positionPartial_sub_sq {h : Vec n × Vec n → ℝ}
    (hh : MemSM h) (k : Fin n) :
    ∫ p, ‖∇ (fun y => positionPartial k (fun p' => h p' - maxwellianProjection h p'.1)
        (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure =
      ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure := by
  simp only [positionPartial_sub_maxwellianProjection_fst hh k]
  exact integral_norm_gradient_sub_maxwellianProjection_sq (positionPartial k h)

/-! ## The projection of the position derivatives -/

/-- **`Π (∂_k f) = ∂_k Π f = 0` when `Π f = 0`** (graph node
`lem:smooth-microscopic-x-regularity#source-term`, part (a): the identity
`Π(∂_k R) = ∂_k Π R = 0` of l.2580 of `main-ndim-projection.tex`, and `Π(∂_k r) = ∂_k Π r = 0`
of l.2591): for `f ∈ 𝒮_M` with `Π f = 0`, the projection of `∂_{x_k} f` vanishes, because `Π`
commutes with `∂_{x_k}` on `𝒮_M`. -/
theorem maxwellianProjection_positionPartial_eq_zero {f : Vec n × Vec n → ℝ} (hf : MemSM f)
    (hf0 : ∀ x, maxwellianProjection f x = 0) (k : Fin n) (x : Vec n) :
    maxwellianProjection (positionPartial k f) x = 0 := by
  have h0 : maxwellianProjection f = fun _ => 0 := funext hf0
  rw [← hf.fderiv_maxwellianProjection_apply k x, h0, fderiv_const_apply, zero_apply]

/-! ## The pairing with `∂_k q` vanishes -/

/-- **`⟨∂_k R, ∂_k q⟩_𝓗 = 0`** (graph node `lem:smooth-microscopic-x-regularity#source-term`,
part (b): the first identity of l.2582–2586 of `main-ndim-projection.tex`): for `h, R ∈ 𝒮_M`
with `Π R = 0` and `q = Π h` (`eq:flux-defect`, l.2117–2125), the derivative `∂_k q` is
independent of `y` and `Π (∂_k R) = 0`, so `∂_k R` is orthogonal to `∂_k q` in `𝓗`. -/
theorem integral_positionPartial_mul_positionPartial_fun_fst_eq_zero
    {h R : Vec n × Vec n → ℝ} (hh : MemSM h) (hR : MemSM R)
    (hR0 : ∀ x, maxwellianProjection R x = 0) (k : Fin n) :
    ∫ p, positionPartial k R p * positionPartial k (fun p' => maxwellianProjection h p'.1) p
      ∂gaussianPhaseMeasure = 0 := by
  have ha : MemLp (fun x => fderiv ℝ (maxwellianProjection h) x (EuclideanSpace.single k 1)) 2
      torusVolume :=
    memLp_torus_of_continuous
      ((hh.contDiff_maxwellianProjection.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h0 := integral_sub_maxwellianProjection_mul
    (memLp_of_memSM (memSM_positionPartial hR k)) ha
  simp only [maxwellianProjection_positionPartial_eq_zero hR hR0, sub_zero] at h0
  exact h0

/-- **`⟨∂_k R, h_k⟩_𝓗 = ⟨∂_k R, ∂_k r⟩_𝓗`** (graph node
`lem:smooth-microscopic-x-regularity#source-term`, part (b'): the second identity of
l.2582–2590 of `main-ndim-projection.tex`): for `h, R ∈ 𝒮_M` with `Π R = 0`, `h_k = ∂_{x_k} h`
and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125), since `h_k = ∂_k q + ∂_k r` and
`⟨∂_k R, ∂_k q⟩_𝓗 = 0`. -/
theorem integral_positionPartial_mul_positionPartial_eq {h R : Vec n × Vec n → ℝ}
    (hh : MemSM h) (hR : MemSM R) (hR0 : ∀ x, maxwellianProjection R x = 0) (k : Fin n) :
    ∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure =
      ∫ p, positionPartial k R p
          * positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p
        ∂gaussianPhaseMeasure := by
  have hRk := memLp_of_memSM (memSM_positionPartial hR k)
  have iq : Integrable (fun p => positionPartial k R p
      * positionPartial k (fun p' => maxwellianProjection h p'.1) p) gaussianPhaseMeasure :=
    hRk.integrable_mul (memLp_of_memSM (memSM_positionPartial hh.maxwellianProjection_fst k))
  have ir : Integrable (fun p => positionPartial k R p
      * positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p)
      gaussianPhaseMeasure :=
    hRk.integrable_mul (memLp_of_memSM (memSM_positionPartial hh.sub_maxwellianProjection_fst k))
  have hsplit : (fun p => positionPartial k R p * positionPartial k h p) = fun p =>
      positionPartial k R p * positionPartial k (fun p' => maxwellianProjection h p'.1) p
        + positionPartial k R p
          * positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p := by
    funext p
    rw [positionPartial_sub_maxwellianProjection_fst hh k p,
      positionPartial_maxwellianProjection_fst hh k p]
    ring
  rw [hsplit, integral_add iq ir,
    integral_positionPartial_mul_positionPartial_fun_fst_eq_zero hh hR hR0 k, zero_add]

/-! ## The Poincaré inequality for `∂_k r` -/

/-- **`‖∂_k r‖_𝓗 ≤ ‖∇_y ∂_k r‖_𝓗`** (graph node `lem:smooth-microscopic-x-regularity#source-term`,
part (c): l.2591–2593 of `main-ndim-projection.tex`): for `h ∈ 𝒮_M` and `r = (I − Π) h`
(`eq:flux-defect`, l.2117–2125), `Π (∂_k r) = ∂_k Π r = 0`, so the Gaussian Poincaré inequality
`eq:gaussian-poincare` (l.2205–2212) applies to `∂_k r`. -/
theorem sqrt_integral_positionPartial_sub_maxwellianProjection_sq_le
    {h : Vec n × Vec n → ℝ} (hh : MemSM h) (k : Fin n) :
    Real.sqrt (∫ p, positionPartial k (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2
        ∂gaussianPhaseMeasure) ≤
      Real.sqrt (∫ p, ‖∇ (fun y => positionPartial k
          (fun p' => h p' - maxwellianProjection h p'.1) (p.1, y)) p.2‖ ^ 2
        ∂gaussianPhaseMeasure) :=
  sqrt_integral_sq_le_sqrt_integral_norm_gradient_sq
    (memSM_positionPartial hh.sub_maxwellianProjection_fst k)
    (ae_of_all _ (maxwellianProjection_positionPartial_eq_zero hh.sub_maxwellianProjection_fst
      (maxwellianProjection_sub_maxwellianProjection h) k))

/-! ## The source bound -/

/-- **The first inequality of `eq:x-source-bound`** (graph node
`lem:smooth-microscopic-x-regularity#source-term`, part (d1): l.2594–2603 of
`main-ndim-projection.tex`): there is `C ≥ 0`, chosen before `ε`, `h` and `R`, such that for
every `ε > 0` and all `h, R ∈ 𝒮_M` with `Π R = 0`, with `h_k = ∂_{x_k} h`,
`ε |Σ_k ⟨∂_k R, h_k⟩_𝓗| ≤ C ε ‖∇_x R‖_𝓗 ‖∇_y∇_x h‖_𝓗`, where `‖∇_x R‖²_𝓗 = Σ_k ∫ (∂_k R)²` and
`‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. One can take `C = 1`. -/
theorem mul_abs_sum_integral_positionPartial_mul_le_mul :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
      (∀ x, maxwellianProjection R x = 0) →
        ε * |∑ k, ∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure| ≤
          C * ε * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure)
            * Real.sqrt (∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
                ∂gaussianPhaseMeasure) := by
  refine ⟨1, zero_le_one, fun ε hε h R hh hR hR0 => ?_⟩
  have hk : ∀ k : Fin n,
      |∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure| ≤
        Real.sqrt (∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure)
          * Real.sqrt (∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
              ∂gaussianPhaseMeasure) := fun k => by
    rw [integral_positionPartial_mul_positionPartial_eq hh hR hR0 k,
      ← integral_norm_gradient_positionPartial_sub_sq hh k]
    exact (abs_integral_mul_le_sqrt_mul_sqrt (memLp_of_memSM (memSM_positionPartial hR k))
      (memLp_of_memSM (memSM_positionPartial hh.sub_maxwellianProjection_fst k))).trans
      (mul_le_mul_of_nonneg_left
        (sqrt_integral_positionPartial_sub_maxwellianProjection_sq_le hh k) (Real.sqrt_nonneg _))
  have hX : ∀ k : Fin n, 0 ≤ ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure :=
    fun k => integral_nonneg fun p => sq_nonneg _
  have hY : ∀ k : Fin n,
      0 ≤ ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure :=
    fun k => integral_nonneg fun p => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ => hk k).trans (Real.sum_sqrt_mul_sqrt_le _ hX hY)))
    hε.le).trans_eq ?_
  ring

/-- **`eq:x-source-bound`** (graph node `lem:smooth-microscopic-x-regularity#source-term`,
part (d2): l.2594–2612 of `main-ndim-projection.tex`): there is `C ≥ 0`, chosen before `ε`, `h`
and `R`, such that for every `ε > 0` and all `h, R ∈ 𝒮_M` with `Π R = 0`, with
`h_k = ∂_{x_k} h`,
`ε |Σ_k ⟨∂_k R, h_k⟩_𝓗| ≤ (8ε)⁻¹ ‖∇_y∇_x h‖²_𝓗 + C ε³ ‖∇_x R‖²_𝓗`, where
`‖∇_x R‖²_𝓗 = Σ_k ∫ (∂_k R)²` and `‖∇_y∇_x h‖²_𝓗 = Σ_k ∫ |∇_y h_k|²`. It follows from the first
inequality by Young's inequality, for every `ε > 0`. One can take `C = 2`. -/
theorem mul_abs_sum_integral_positionPartial_mul_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
      (∀ x, maxwellianProjection R x = 0) →
        ε * |∑ k, ∫ p, positionPartial k R p * positionPartial k h p ∂gaussianPhaseMeasure| ≤
          (8 * ε)⁻¹ * ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
              ∂gaussianPhaseMeasure
            + C * ε ^ 3 * ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure := by
  obtain ⟨C, -, hC⟩ := mul_abs_sum_integral_positionPartial_mul_le_mul (n := n)
  refine ⟨2 * C ^ 2, by positivity, fun ε hε h R hh hR hR0 => ?_⟩
  have hX : 0 ≤ ∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun p => sq_nonneg _
  have hY : 0 ≤ ∑ k, ∫ p, ‖∇ (fun y => positionPartial k h (p.1, y)) p.2‖ ^ 2
      ∂gaussianPhaseMeasure :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun p => sq_nonneg _
  refine (hC ε hε h R hh hR hR0).trans ((mul_mul_mul_le_inv_mul_sq_add hε).trans_eq ?_)
  rw [Real.sq_sqrt hX, Real.sq_sqrt hY]

end StationaryKFP
