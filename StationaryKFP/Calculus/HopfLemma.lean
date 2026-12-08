/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The Hopf boundary point lemma

The Hopf lemma at a zero (Gilbarg–Trudinger, Lemma 3.4, with the remark that at a zero the sign
of `c` does not matter): a `C²` function `u` with `aΔu + β·∇u + c u ≤ 0` in a ball `B(p, R)`
(`a > 0` a constant, `β` and `c` continuous, `c` of either sign), positive in the ball and zero
at a point `z` of its boundary, has a negative outward derivative, `∇u(z)·(z − p) < 0`.

This is the Hopf step of the Kato–Hopf route (ruling R6), assembled in
`StationaryKFP.Macroscopic.Positivity`. With Kato's bound and the nodal lemma it replaces the strong
maximum principle that `main-ndim-projection.tex` (commit `1f1676f`) cites at l.232–237 for the
positivity of the normalized solution of `eq:stationary-approx`. No maximum principle is assumed:
the one comparison the proof needs is proved here from the first-order condition at an interior
minimum (Mathlib's `IsLocalMin.fderiv_eq_zero`) and the second-order one
(`laplacian_nonneg_of_isLocalMin`, `Calculus/Composition`). No graph node of its own.


The proof is the one of Gilbarg–Trudinger. Bounds `B` for `‖β‖` and `K` for `|c|` on the closed
ball fix `α > 0` so large that the barrier `w(x) = exp(−α‖x − p‖²) − exp(−αR²)` has
`aΔw + β·∇w − K w > 0` on the annulus `R/2 < ‖x − p‖ < R`. Let `m > 0` be the minimum of `u` on
the sphere `‖x − p‖ = R/2`. Then `u − m w ≥ 0` on both spheres bounding the annulus, and a
negative interior minimum of `u − m w` is impossible: there `∇u = m ∇w`, `Δu ≥ m Δw` and
`0 < u < m w`, so `c u ≥ −K m w` whatever the sign of `c`, and
`0 ≥ aΔu + β·∇u + c u ≥ m (aΔw + β·∇w − K w) > 0`. So `u ≥ m w` on the closed annulus, with
equality at `z`, and the derivative of `u − m w` at `z` towards `p` is nonnegative:
`∇u(z)·(p − z) ≥ 2αmR² exp(−αR²) > 0`.
-/

public section

open Metric Set Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

namespace StationaryKFP

variable {n : ℕ}

/-! ### The barrier -/

/-- The gradient of `x ↦ ‖x − p‖²` is `2 (x − p)`. -/
private theorem hasGradientAt_norm_sub_sq (p x : Vec n) :
    HasGradientAt (fun y => ‖y - p‖ ^ 2) ((2 : ℝ) • (x - p)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id x).sub_const p).norm_sq.congr_fderiv ?_
  ext v
  simp

/-- The Laplacian of `x ↦ ‖x − p‖²` is `2n`. -/
private theorem laplacian_norm_sub_sq (p x : Vec n) :
    Δ (fun y => ‖y - p‖ ^ 2) x = 2 * n := by
  have hg : ContDiff ℝ ∞ (fun y : Vec n => ‖y - p‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  rw [laplacian_eq_divergence_gradient hg, gradient_eq (hasGradientAt_norm_sub_sq p)]
  have h : fderiv ℝ (fun y : Vec n => (2 : ℝ) • (y - p)) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (Vec n) :=
    (((hasFDerivAt_id x).sub_const p).const_smul (2 : ℝ)).fderiv
  simp [divergence, h, mul_comm]

/-- The derivative of the profile `t ↦ exp(−αt) − exp(−αR²)` of the barrier. -/
private theorem hasDerivAt_exp_neg_mul_sub (α R t : ℝ) :
    HasDerivAt (fun s => Real.exp (-α * s) - Real.exp (-α * R ^ 2))
      (-α * Real.exp (-α * t)) t := by
  have h := ((hasDerivAt_id' (x := t)).const_mul (-α)).exp.sub_const (Real.exp (-α * R ^ 2))
  convert h using 1
  ring

/-- The barrier `w(x) = exp(−α‖x − p‖²) − exp(−αR²)` is `C²`, with
`∂_v w(x) = −2α exp(−α‖x − p‖²) ⟪x − p, v⟫` and
`Δw(x) = (4α²‖x − p‖² − 2αn) exp(−α‖x − p‖²)`. -/
private theorem exists_hopfBarrier (α R : ℝ) (p : Vec n) :
    ∃ w : Vec n → ℝ, ContDiff ℝ 2 w ∧
      (∀ x, w x = Real.exp (-α * ‖x - p‖ ^ 2) - Real.exp (-α * R ^ 2)) ∧
      (∀ x v, fderiv ℝ w x v = -2 * α * Real.exp (-α * ‖x - p‖ ^ 2) * ⟪x - p, v⟫) ∧
      ∀ x, Δ w x = (4 * α ^ 2 * ‖x - p‖ ^ 2 - 2 * α * n) * Real.exp (-α * ‖x - p‖ ^ 2) := by
  have hΦ : ContDiff ℝ 2 (fun s : ℝ => Real.exp (-α * s) - Real.exp (-α * R ^ 2)) := by
    fun_prop
  have hg : ContDiff ℝ 2 (fun y : Vec n => ‖y - p‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hΦ' : deriv (fun s => Real.exp (-α * s) - Real.exp (-α * R ^ 2)) =
      fun t => -α * Real.exp (-α * t) :=
    funext fun t => (hasDerivAt_exp_neg_mul_sub α R t).deriv
  have hΦ'' : ∀ t, deriv (deriv (fun s => Real.exp (-α * s) - Real.exp (-α * R ^ 2))) t =
      α ^ 2 * Real.exp (-α * t) := fun t => by
    rw [hΦ', (((hasDerivAt_id' (x := t)).const_mul (-α)).exp.const_mul (-α)).deriv]
    ring
  refine ⟨fun y => Real.exp (-α * ‖y - p‖ ^ 2) - Real.exp (-α * R ^ 2), hΦ.comp hg,
    fun x => rfl, fun x v => ?_, fun x => ?_⟩
  · have h := (hasDerivAt_exp_neg_mul_sub α R (‖x - p‖ ^ 2)).comp_hasFDerivAt x
      (hasGradientAt_norm_sub_sq p x).hasFDerivAt
    have h' : HasFDerivAt (fun y => Real.exp (-α * ‖y - p‖ ^ 2) - Real.exp (-α * R ^ 2)) _ x :=
      h
    rw [h'.fderiv]
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_eq_mul]
    ring
  · rw [laplacian_comp hΦ hg x, hΦ'', hΦ', laplacian_norm_sub_sq,
      (hasGradientAt_norm_sub_sq p x).gradient, norm_smul]
    simp only [Real.norm_ofNat]
    ring

/-! ### The comparison -/

/-- The contradiction at a negative interior minimum of `u − m w`: there `∇u = m ∇w`,
`Δu ≥ m Δw` and `0 < u < m w`, so `aΔu + ⟪β, ∇u⟫ + c u ≥ m (aΔw + ⟪β, ∇w⟫ − K w) > 0` by the
choice of `α`. -/
private theorem not_isLocalMin_sub_smul_barrier {a α m B K R : ℝ} {u w c : Vec n → ℝ}
    {β : Vec n → Vec n} {p x : Vec n} (ha : 0 < a) (hR : 0 < R) (hα1 : 1 ≤ α)
    (hαD : 2 * a * n + 2 * R * B + K + 1 ≤ α * (a * R ^ 2)) (hm : 0 < m) (hK0 : 0 ≤ K)
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hwx : w x = Real.exp (-α * ‖x - p‖ ^ 2) - Real.exp (-α * R ^ 2))
    (hwd : fderiv ℝ w x (β x) = -2 * α * Real.exp (-α * ‖x - p‖ ^ 2) * ⟪x - p, β x⟫)
    (hwΔ : Δ w x = (4 * α ^ 2 * ‖x - p‖ ^ 2 - 2 * α * n) * Real.exp (-α * ‖x - p‖ ^ 2))
    (hx₁ : R / 2 < ‖x - p‖) (hx₂ : ‖x - p‖ ≤ R) (hβx : ‖β x‖ ≤ B) (hcx : |c x| ≤ K)
    (hLx : a * Δ u x + ⟪β x, ∇ u x⟫ + c x * u x ≤ 0) (hux : 0 < u x)
    (hmin : IsLocalMin (u - m • w) x) (hneg : u x < m * w x) : False := by
  obtain ⟨E, hE_def⟩ : ∃ E, E = Real.exp (-α * ‖x - p‖ ^ 2) := ⟨_, rfl⟩
  rw [← hE_def] at hwx hwd hwΔ
  have hE : 0 < E := hE_def ▸ Real.exp_pos _
  have hα : 0 < α := one_pos.trans_le hα1
  -- the first- and second-order conditions at the minimum
  have hud : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have hwdx : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
  have hd : fderiv ℝ (u - m • w) x = 0 := hmin.fderiv_eq_zero
  rw [fderiv_sub hud (hwdx.const_smul m), fderiv_const_smul hwdx] at hd
  have hgrad : ⟪β x, ∇ u x⟫ = m * fderiv ℝ w x (β x) := by
    have h := congrArg (fun L : Vec n →L[ℝ] ℝ => L (β x)) hd
    simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply] at h
    rw [real_inner_comm, inner_gradient_left]
    linarith
  have hψ : ContDiff ℝ 2 (u - m • w) := hu.sub (hw.const_smul m)
  have hΔ : 0 ≤ Δ (u - m • w) x := laplacian_nonneg_of_isLocalMin hψ hmin
  rw [ContDiffAt.laplacian_sub (f₁ := u) (f₂ := m • w) hu.contDiffAt
    (hw.const_smul m).contDiffAt, InnerProductSpace.laplacian_smul m hw.contDiffAt,
    smul_eq_mul] at hΔ
  -- the estimates of the three terms
  have h1 : a * (m * ((4 * α ^ 2 * ‖x - p‖ ^ 2 - 2 * α * n) * E)) ≤ a * Δ u x := by
    rw [← hwΔ]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hr : R ^ 2 ≤ 4 * ‖x - p‖ ^ 2 := by
    have h := mul_le_mul hx₁.le hx₁.le (by positivity) (norm_nonneg _)
    linarith
  have h2 : a * m * α ^ 2 * E * R ^ 2 ≤ a * m * α ^ 2 * E * (4 * ‖x - p‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have hinner : ⟪x - p, β x⟫ ≤ R * B :=
    (real_inner_le_norm _ _).trans (mul_le_mul hx₂ hβx (norm_nonneg _) hR.le)
  have h3 : 2 * α * m * E * ⟪x - p, β x⟫ ≤ 2 * α * m * E * (R * B) :=
    mul_le_mul_of_nonneg_left hinner (by positivity)
  have h4 : -K * u x ≤ c x * u x :=
    mul_le_mul_of_nonneg_right (neg_le_of_abs_le hcx) hux.le
  have h5 : K * u x ≤ K * (m * w x) := mul_le_mul_of_nonneg_left hneg.le hK0
  have hwE : w x ≤ E := by
    rw [hwx]
    linarith [Real.exp_pos (-α * R ^ 2)]
  have h6 : K * m * w x ≤ K * m * E := mul_le_mul_of_nonneg_left hwE (by positivity)
  -- the choice of `α`
  have hP : 1 ≤ a * α ^ 2 * R ^ 2 - 2 * a * α * n - 2 * α * R * B - K := by
    have h := mul_le_mul_of_nonneg_left hαD hα.le
    have hK : K ≤ K * α := le_mul_of_one_le_right hK0 hα1
    linarith
  have h7 : m * E * 1 ≤ m * E * (a * α ^ 2 * R ^ 2 - 2 * a * α * n - 2 * α * R * B - K) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  rw [hgrad, hwd] at hLx
  linarith [mul_pos hm hE]

/-- `u ≥ m w` on the closed annulus `R/2 ≤ ‖x − p‖ ≤ R`, where `m > 0` is the minimum of `u` on
the inner sphere. -/
private theorem mul_barrier_le_of_mem_annulus {a α m B K R : ℝ} {u w c : Vec n → ℝ}
    {β : Vec n → Vec n} {p : Vec n} (ha : 0 < a) (hR : 0 < R) (hα1 : 1 ≤ α)
    (hαD : 2 * a * n + 2 * R * B + K + 1 ≤ α * (a * R ^ 2)) (hm : 0 < m) (hK0 : 0 ≤ K)
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hwx : ∀ x, w x = Real.exp (-α * ‖x - p‖ ^ 2) - Real.exp (-α * R ^ 2))
    (hwd : ∀ x v, fderiv ℝ w x v = -2 * α * Real.exp (-α * ‖x - p‖ ^ 2) * ⟪x - p, v⟫)
    (hwΔ : ∀ x, Δ w x = (4 * α ^ 2 * ‖x - p‖ ^ 2 - 2 * α * n) * Real.exp (-α * ‖x - p‖ ^ 2))
    (hβ : ∀ x ∈ closedBall p R, ‖β x‖ ≤ B) (hc : ∀ x ∈ closedBall p R, ‖c x‖ ≤ K)
    (hL : ∀ x ∈ ball p R, a * Δ u x + ⟪β x, ∇ u x⟫ + c x * u x ≤ 0)
    (hpos : ∀ x ∈ ball p R, 0 < u x) (hmS : ∀ x ∈ sphere p (R / 2), m ≤ u x) :
    ∀ x ∈ closedBall p R ∩ {x | R / 2 ≤ dist x p}, m * w x ≤ u x := by
  set A := closedBall p R ∩ {x | R / 2 ≤ dist x p}
  have hA : IsCompact A := (isCompact_closedBall p R).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  intro x hx
  have hψc : Continuous (u - m • w) := hu.continuous.sub (hw.continuous.const_smul m)
  obtain ⟨x₀, hx₀, hx₀min⟩ := hA.exists_isMinOn ⟨x, hx⟩ hψc.continuousOn
  suffices h : 0 ≤ (u - m • w) x₀ by
    have h' := (isMinOn_iff.mp hx₀min x hx).trans' h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg] at h'
    exact h'
  by_contra hneg
  rw [not_le] at hneg
  have hneg' : u x₀ < m * w x₀ := by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_neg] using hneg
  obtain ⟨hx₀R, hx₀R2⟩ := hx₀
  rw [mem_closedBall] at hx₀R
  rw [mem_ofPred_eq] at hx₀R2
  rcases hx₀R2.lt_or_eq with hlt | heq
  · rcases hx₀R.lt_or_eq with hlt' | heq'
    · -- an interior point of the annulus: a local minimum of `u − m w`
      have hAx₀ : A ∈ 𝓝 x₀ := by
        have h1 : ball p R ∈ 𝓝 x₀ := isOpen_ball.mem_nhds (mem_ball.2 hlt')
        have h2 : {y | R / 2 < dist y p} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hlt
        filter_upwards [h1, h2] with y hy1 hy2
        exact ⟨ball_subset_closedBall hy1, le_of_lt hy2⟩
      have hx₀b : x₀ ∈ ball p R := mem_ball.2 hlt'
      rw [dist_eq_norm] at hlt hx₀R
      have hcx : |c x₀| ≤ K := by
        rw [← Real.norm_eq_abs]
        exact hc x₀ (ball_subset_closedBall hx₀b)
      exact not_isLocalMin_sub_smul_barrier ha hR hα1 hαD hm hK0 hu hw (hwx x₀)
        (hwd x₀ (β x₀)) (hwΔ x₀) hlt hx₀R (hβ x₀ (ball_subset_closedBall hx₀b)) hcx
        (hL x₀ hx₀b) (hpos x₀ hx₀b) (hx₀min.isLocalMin hAx₀) hneg'
    · -- the outer sphere: `w = 0` and `u ≥ 0`
      have hw0 : w x₀ = 0 := by
        rw [hwx, ← dist_eq_norm, heq', sub_self]
      have hu0 : 0 ≤ u x₀ := by
        have hsub : closure (ball p R) ⊆ {y | 0 ≤ u y} :=
          closure_minimal (fun y hy => (hpos y hy).le)
            (isClosed_le continuous_const hu.continuous)
        rw [closure_ball p hR.ne'] at hsub
        exact hsub (mem_closedBall.2 hx₀R)
      rw [hw0, mul_zero] at hneg'
      linarith
  · -- the inner sphere: `u ≥ m ≥ m w`
    have hux₀ : m ≤ u x₀ := hmS x₀ (mem_sphere.2 heq.symm)
    have hw1 : w x₀ ≤ 1 := by
      rw [hwx]
      have h1 : Real.exp (-α * ‖x₀ - p‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      linarith [Real.exp_pos (-α * R ^ 2)]
    have : m * w x₀ ≤ m := mul_le_of_le_one_right hm.le hw1
    linarith

/-! ### The Hopf lemma -/

/-- **The Hopf boundary point lemma at a zero.** Let `a > 0`, let `β` and `c` be continuous (`c`
of either sign), and let `u` be `C²` with `aΔu + β·∇u + c u ≤ 0` and `u > 0` in the ball
`B(p, R)`. If `u` vanishes at a point `z` with `‖z − p‖ = R`, then its outward derivative at `z`
is negative: `∇u(z)·(z − p) < 0` (Gilbarg–Trudinger, Lemma 3.4). This is the Hopf step of the
Kato–Hopf route (ruling R6), in place of the strong maximum principle cited at l.232–237 of
`main-ndim-projection.tex`. -/
theorem inner_gradient_sub_neg_of_pos_on_ball {a : ℝ} (ha : 0 < a) {β : Vec n → Vec n}
    (hβ : Continuous β) {c : Vec n → ℝ} (hc : Continuous c) {u : Vec n → ℝ}
    (hu : ContDiff ℝ 2 u) {p z : Vec n} {R : ℝ} (hR : 0 < R)
    (hL : ∀ x ∈ Metric.ball p R, a * Δ u x + ⟪β x, ∇ u x⟫ + c x * u x ≤ 0)
    (hpos : ∀ x ∈ Metric.ball p R, 0 < u x) (hz : dist z p = R) (hz0 : u z = 0) :
    ⟪∇ u z, z - p⟫ < 0 := by
  -- bounds for `β` and `c` on the closed ball, and the exponent `α`
  obtain ⟨B, hB⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hβ.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hc.continuousOn
  have hzb : z ∈ closedBall p R := mem_closedBall.2 hz.le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z hzb)
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = max 1 ((2 * a * n + 2 * R * B + K + 1) / (a * R ^ 2)) :=
    ⟨_, rfl⟩
  have hα1 : 1 ≤ α := hα_def ▸ le_max_left _ _
  have hαD : 2 * a * n + 2 * R * B + K + 1 ≤ α * (a * R ^ 2) := by
    rw [← div_le_iff₀ (by positivity), hα_def]
    exact le_max_right _ _
  -- the barrier
  obtain ⟨w, hw, hwx, hwd, hwΔ⟩ := exists_hopfBarrier (n := n) α R p
  -- the minimum `m` of `u` on the inner sphere
  have hmid : p + (1 / 2 : ℝ) • (z - p) ∈ sphere p (R / 2) := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, hz,
      Real.norm_of_nonneg (by norm_num)]
    ring
  obtain ⟨q, hq, hqmin⟩ :=
    (isCompact_sphere p (R / 2)).exists_isMinOn ⟨_, hmid⟩ hu.continuous.continuousOn
  have hqb : q ∈ ball p R := mem_ball.2 (by rw [mem_sphere.1 hq]; linarith)
  have hm : 0 < u q := hpos q hqb
  -- the comparison `u ≥ m w` on the closed annulus
  have hcmp := mul_barrier_le_of_mem_annulus ha hR hα1 hαD hm hK0 hu hw hwx hwd hwΔ hB hK hL hpos
    (isMinOn_iff.mp hqmin)
  -- the derivative of `u − m w` at `z` towards `p`
  set A := closedBall p R ∩ {x | R / 2 ≤ dist x p}
  have hzmin : IsMinOn (u - u q • w) A z := by
    refine isMinOn_iff.mpr fun x hx => ?_
    have hwz : w z = 0 := by rw [hwx, ← dist_eq_norm, hz, sub_self]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz0, hwz, mul_zero, sub_zero,
      sub_nonneg]
    exact hcmp x hx
  have hcone : p - z ∈ posTangentConeAt A z := by
    refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hdist : dist (z + t • (p - z)) p = (1 - t) * R := by
      rw [dist_eq_norm, show z + t • (p - z) - p = (1 - t) • (z - p) by module, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.2]), ← dist_eq_norm, hz]
    refine ⟨mem_closedBall.2 ?_, ?_⟩
    · rw [hdist]
      linarith [mul_pos ht.1 hR]
    · rw [mem_ofPred_eq, hdist]
      linarith [mul_le_mul_of_nonneg_right ht.2.le hR.le]
  have hud : DifferentiableAt ℝ u z := hu.differentiable (by simp) z
  have hwdz : DifferentiableAt ℝ w z := hw.differentiable (by simp) z
  have h0 := hzmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hud.sub (hwdz.const_smul (u q))).hasFDerivAt.hasFDerivWithinAt hcone
  rw [fderiv_sub hud (hwdz.const_smul (u q)), fderiv_const_smul hwdz] at h0
  simp only [sub_apply, smul_apply, smul_eq_mul, hwd] at h0
  have hzp : ⟪z - p, p - z⟫ = -R ^ 2 := by
    rw [← neg_sub z p, inner_neg_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hz]
  rw [hzp] at h0
  have hfz : fderiv ℝ u z (z - p) = -fderiv ℝ u z (p - z) := by
    rw [← map_neg, neg_sub]
  rw [inner_gradient_left, hfz]
  have hpos' : 0 < 2 * α * u q * Real.exp (-α * ‖z - p‖ ^ 2) * R ^ 2 := by
    have hα : 0 < α := one_pos.trans_le hα1
    positivity
  linarith

end StationaryKFP
