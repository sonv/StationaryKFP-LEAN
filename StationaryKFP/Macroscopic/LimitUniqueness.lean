/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.H1ChainRule
import StationaryKFP.Torus.H1Truncation
import StationaryKFP.Torus.H1Basics
import StationaryKFP.Torus.ZeroWeakGradient
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Lattice

/-!
# `lem:limit-uniqueness`

Graph node `lem:limit-uniqueness` of `main-ndim-projection.tex` (commit
`1f1676f`, statement l.3835–3843, proof l.3845–3940) and its steps `#admissible-truncations`
(l.3852–3898), `#two-tests` (l.3900–3926), `#truncation-constant` (l.3925–3931) and
`#quotient-constant` (l.3933–3938): if `u, w ∈ 𝓘_b` both solve
`eq:selected-limit-variational` and `Λ⁻¹ ≤ w ≤ Λ` almost everywhere for a constant `Λ ≥ 1`,
then `u = w` in `H¹(𝕋ⁿ)`.

The lemma is proved as written, with the Lipschitz truncations: `T_{kΛ}(u)`, the reciprocal
`w⁻¹` and the product `T_{kΛ}(u)/w`, through the forms of `ext:sobolev-chain-rule` in
`Torus/H1ChainRule` and `Torus/H1Truncation`; the identification of `T_k(θ)` with
`T_k(T_{kΛ}(u)/w)`; the two tests with `T_k(θ)` and `T_k(θ)²/2`; the zero-gradient lemma of
`Torus/ZeroWeakGradient`; and the choice of `k`. It needs neither `∇·b = 0` nor `n ≥ 2`.

The route is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality
argument, the Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route,
elliptic regularity, a mollifier library or outside code. No solution `u_ε` of
`eq:stationary-approx` enters.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **`#admissible-truncations`, the first two moves** (graph node
`lem:limit-uniqueness#admissible-truncations`, l.3854–3869): for `u, w ∈ 𝓘_b` with
`Λ⁻¹ ≤ w ≤ Λ` almost everywhere on the cell (`Λ ≥ 1`) and `k > 0`:
`ũ = T_{kΛ}(u) ∈ 𝓘_b ∩ L^∞` with gradient `∇u` on `{|u| < kΛ}` and `0` on the complement, so
`b·∇ũ = 0` (l.3854–3859); `w⁻¹ ∈ 𝓘_b ∩ L^∞` with `∇(w⁻¹) = −w⁻²∇w` (l.3860–3861); and
`ũ/w ∈ 𝓘_b ∩ L^∞` with `∇(ũ/w) = ∇ũ/w − ũ∇w/w²` and `b·∇(ũ/w) = 0` almost everywhere
(l.3862–3869). The `L^∞` bounds are `|ũ| ≤ kΛ` everywhere, `|w⁻¹| ≤ Λ` and `|ũ/w| ≤ kΛ²` almost
everywhere on the cell. Route: `IsFirstIntegral.truncate` at level `kΛ`,
`IsFirstIntegral.inv_of_le` with `a = Λ⁻¹`, and `IsFirstIntegral.mul_of_bounded` for
`ũ · w⁻¹`, rewritten pointwise as `ũ/w` and its gradient. -/
theorem IsFirstIntegral.truncate_div {b : Vec n → Vec n} {u w : Vec n → ℝ}
    {Du Dw : Vec n → Vec n} (hu : IsFirstIntegral b u Du) (hw : IsFirstIntegral b w Dw)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) {k : ℝ}
    (hk : 0 < k) :
    (IsFirstIntegral b (fun x => max (-(k * Λ)) (min (u x) (k * Λ)))
        (fun x => if |u x| < k * Λ then Du x else 0) ∧
      ∀ x, |max (-(k * Λ)) (min (u x) (k * Λ))| ≤ k * Λ) ∧
    (IsFirstIntegral b (fun x => (w x)⁻¹) (fun x => -((w x) ^ 2)⁻¹ • Dw x) ∧
      ∀ᵐ x ∂torusVolume, |(w x)⁻¹| ≤ Λ) ∧
    (IsFirstIntegral b (fun x => max (-(k * Λ)) (min (u x) (k * Λ)) / w x)
        (fun x => (w x)⁻¹ • (if |u x| < k * Λ then Du x else 0) -
          (max (-(k * Λ)) (min (u x) (k * Λ)) / w x ^ 2) • Dw x) ∧
      ∀ᵐ x ∂torusVolume, |max (-(k * Λ)) (min (u x) (k * Λ)) / w x| ≤ k * Λ ^ 2) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hkΛ : 0 < k * Λ := mul_pos hk hΛ0
  have hT := IsFirstIntegral.truncate hu (k * Λ)
  have hTb : ∀ x, |max (-(k * Λ)) (min (u x) (k * Λ))| ≤ k * Λ := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hI := IsFirstIntegral.inv_of_le hw (inv_pos.2 hΛ0) (hwΛ.mono fun x hx => hx.1)
  have hIb : ∀ᵐ x ∂torusVolume, |(w x)⁻¹| ≤ Λ := by
    filter_upwards [hwΛ] with x hx
    have hw0 : 0 < w x := lt_of_lt_of_le (inv_pos.2 hΛ0) hx.1
    rw [abs_of_pos (inv_pos.2 hw0)]
    calc (w x)⁻¹ ≤ (Λ⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hΛ0) hx.1
      _ = Λ := inv_inv Λ
  have hP := IsFirstIntegral.mul_of_bounded hT hI (M := max (k * Λ) Λ)
    (Eventually.of_forall fun x => (hTb x).trans (le_max_left _ _))
    (hIb.mono fun x hx => hx.trans (le_max_right _ _))
  refine ⟨⟨hT, hTb⟩, ⟨hI, hIb⟩, ?_, ?_⟩
  · convert hP using 1
    · funext x
      exact div_eq_mul_inv _ _
    · funext x
      simp only [neg_smul, smul_neg, smul_smul, div_eq_mul_inv]
      abel
  · filter_upwards [hIb] with x hx
    rw [div_eq_mul_inv, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (hTb x) hx (abs_nonneg _) hkΛ.le

/-- **`#admissible-truncations`, the set identities** (graph node
`lem:limit-uniqueness#admissible-truncations`, l.3870–3879): for `Λ ≥ 1`, `k > 0` and
`Λ⁻¹ ≤ w ≤ Λ` almost everywhere on the cell: `ũ = u` where `|u| ≤ kΛ` (l.3873), and almost
everywhere on the cell `T_k(θ) = T_k(ũ/w)` and `{|θ| < k} = {|ũ/w| < k} ⊂ {|u| < kΛ}`
(l.3876–3878). The identities hold where the bounds on `w` hold, hence only almost everywhere
(and `x / 0 = 0` in Lean); no regularity of `u` or `w` is needed. Route: pointwise case analysis
`u > kΛ`, `u < −kΛ`, `|u| ≤ kΛ` (l.3870–3873), with `w > 0`. -/
theorem ae_truncate_quotient_eq_truncate_div {u w : Vec n → ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) {k : ℝ} (hk : 0 < k) :
    (∀ x, |u x| ≤ k * Λ → max (-(k * Λ)) (min (u x) (k * Λ)) = u x) ∧
    ∀ᵐ x ∂torusVolume,
      max (-k) (min (u x / w x) k) =
          max (-k) (min (max (-(k * Λ)) (min (u x) (k * Λ)) / w x) k) ∧
        (|u x / w x| < k ↔ |max (-(k * Λ)) (min (u x) (k * Λ)) / w x| < k) ∧
        (|u x / w x| < k → |u x| < k * Λ) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hkΛ : 0 < k * Λ := mul_pos hk hΛ0
  have hid : ∀ x, |u x| ≤ k * Λ → max (-(k * Λ)) (min (u x) (k * Λ)) = u x := fun x hx => by
    rw [min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  refine ⟨hid, ?_⟩
  filter_upwards [hwΛ] with x hx
  have hw0 : 0 < w x := lt_of_lt_of_le (inv_pos.2 hΛ0) hx.1
  have hkw : k * w x ≤ k * Λ := mul_le_mul_of_nonneg_left hx.2 hk.le
  have himp : |u x / w x| < k → |u x| < k * Λ := fun h => by
    rw [abs_div, abs_of_pos hw0, div_lt_iff₀ hw0] at h
    exact h.trans_le hkw
  rcases le_or_gt |u x| (k * Λ) with h | h
  · rw [hid x h]
    exact ⟨rfl, Iff.rfl, himp⟩
  rcases lt_abs.1 h with h' | h'
  · have e1 : max (-(k * Λ)) (min (u x) (k * Λ)) = k * Λ := by
      rw [min_eq_right h'.le, max_eq_right (by linarith)]
    have h1 : k ≤ k * Λ / w x := by
      rw [le_div_iff₀ hw0]
      exact hkw
    have h2 : k ≤ u x / w x := h1.trans (div_le_div_of_nonneg_right h'.le hw0.le)
    rw [e1, min_eq_right h2, min_eq_right h1]
    refine ⟨rfl, ⟨fun h3 => ?_, fun h3 => ?_⟩, himp⟩
    · exact absurd h3 (not_lt.2 (h2.trans (le_abs_self _)))
    · exact absurd h3 (not_lt.2 (h1.trans (le_abs_self _)))
  · have e1 : max (-(k * Λ)) (min (u x) (k * Λ)) = -(k * Λ) := by
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    have h1 : -(k * Λ) / w x ≤ -k := by
      rw [div_le_iff₀ hw0]
      linarith
    have h2 : u x / w x ≤ -k :=
      (div_le_div_of_nonneg_right (by linarith : u x ≤ -(k * Λ)) hw0.le).trans h1
    rw [e1, min_eq_left (h2.trans (by linarith)), min_eq_left (h1.trans (by linarith)),
      max_eq_left h2, max_eq_left h1]
    refine ⟨rfl, ⟨fun h3 => ?_, fun h3 => ?_⟩, himp⟩
    · exact absurd h3 (not_lt.2 ((le_neg.1 h2).trans (neg_le_abs _)))
    · exact absurd h3 (not_lt.2 ((le_neg.1 h1).trans (neg_le_abs _)))

/-- **`#admissible-truncations`, the test functions** (graph node
`lem:limit-uniqueness#admissible-truncations`, l.3880–3898): for `u, w ∈ 𝓘_b` with
`Λ⁻¹ ≤ w ≤ Λ` almost everywhere on the cell and `k > 0`, `T_k(θ) ∈ 𝓘_b ∩ L^∞` with gradient `∇θ`
on `{|θ| < k}` and `0` on the complement (l.3880–3889), and `T_k(θ)²/2 ∈ 𝓘_b ∩ L^∞` with gradient
`T_k(θ) ∇T_k(θ)`, which is `θ∇θ` on `{|θ| < k}` and `0` on the complement (l.3890–3896); the last
conjunct is that pointwise identity. Both are admissible test functions (l.3897–3898). Route:
`IsFirstIntegral.truncate` at level `k` applied to `ũ/w` (the first target), the set
identities (the second target) to replace `T_k(ũ/w)` by `T_k(θ)` and `∇(ũ/w)` by `∇θ` on
`{|θ| < k}` (`IsFirstIntegral.congr_ae`), then `IsFirstIntegral.mul_of_bounded` for
`T_k(θ) · T_k(θ)` and `IsFirstIntegral.const_mul` with `1/2`. -/
theorem IsFirstIntegral.truncate_quotient {b : Vec n → Vec n} {u w : Vec n → ℝ}
    {Du Dw : Vec n → Vec n} (hu : IsFirstIntegral b u Du) (hw : IsFirstIntegral b w Dw)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) {k : ℝ}
    (hk : 0 < k) :
    (IsFirstIntegral b (fun x => max (-k) (min (u x / w x) k))
        (fun x => if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0) ∧
      ∀ x, |max (-k) (min (u x / w x) k)| ≤ k) ∧
    (IsFirstIntegral b (fun x => max (-k) (min (u x / w x) k) ^ 2 / 2)
        (fun x => if |u x / w x| < k then
          (u x / w x) • ((w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x) else 0) ∧
      ∀ x, |max (-k) (min (u x / w x) k) ^ 2 / 2| ≤ k ^ 2 / 2) ∧
    ∀ x, max (-k) (min (u x / w x) k) •
        (if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0) =
      if |u x / w x| < k then
        (u x / w x) • ((w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x) else 0 := by
  obtain ⟨-, -, hQ, -⟩ := IsFirstIntegral.truncate_div hu hw hΛ hwΛ hk
  obtain ⟨hid, hae⟩ := ae_truncate_quotient_eq_truncate_div (u := u) hΛ hwΛ hk
  have hTk := IsFirstIntegral.truncate hQ k
  have hTb : ∀ x, |max (-k) (min (u x / w x) k)| ≤ k := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hA : IsFirstIntegral b (fun x => max (-k) (min (u x / w x) k))
      (fun x => if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0) := by
    refine IsFirstIntegral.congr_ae hTk (fun z x => by simp only [hu.1.1 z x, hw.1.1 z x])
      (fun z x => by simp only [hu.1.1 z x, hw.1.1 z x, hu.1.2.1 z x, hw.1.2.1 z x]) ?_ ?_
    · filter_upwards [hae] with x hx
      exact hx.1
    · filter_upwards [hae] with x hx
      by_cases hθ : |u x / w x| < k
      · have hux := hx.2.2 hθ
        simp only [hθ, hux, hid x hux.le, ite_true]
      · simp only [hθ, show ¬|max (-(k * Λ)) (min (u x) (k * Λ)) / w x| < k from
          fun h => hθ (hx.2.1.2 h), ite_false]
  have hpt : ∀ x, max (-k) (min (u x / w x) k) •
      (if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0) =
        if |u x / w x| < k then
          (u x / w x) • ((w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x) else 0 := by
    intro x
    by_cases hθ : |u x / w x| < k
    · rw [min_eq_left (abs_lt.1 hθ).2.le, max_eq_right (abs_lt.1 hθ).1.le]
      simp only [hθ, ite_true]
    · simp only [hθ, ite_false, smul_zero]
  have hB := IsFirstIntegral.const_mul (1 / 2)
    (IsFirstIntegral.mul_of_bounded hA hA (M := k) (Eventually.of_forall hTb)
      (Eventually.of_forall hTb))
  refine ⟨⟨hA, hTb⟩, ⟨?_, fun x => ?_⟩, hpt⟩
  · convert hB using 1
    · funext x
      ring
    · funext x
      rw [← hpt x, ← two_smul ℝ, smul_smul]
      norm_num
  · rw [abs_of_nonneg (by positivity)]
    have := sq_le_sq' (abs_le.1 (hTb x)).1 (abs_le.1 (hTb x)).2
    linarith

/-- **`#two-tests`** (graph node `lem:limit-uniqueness#two-tests`, l.3900–3926): for two solutions
`u, w ∈ 𝓘_b` of `eq:selected-limit-variational` with `Λ⁻¹ ≤ w ≤ Λ` almost everywhere on the cell
and `k > 0`, with `j_u = ∇u + c u`, `j_w = ∇w + c w` and the integrals over `{|θ| < k}` written as
integrals of `if |θ| < k then … else 0` over the cell:
* `j_u, j_w ∈ L²(𝕋ⁿ; ℝⁿ)` (l.3900–3901), and `j_u = θ j_w + w ∇θ` almost everywhere (l.3902–3907);
* the three integrands below are integrable ("All integrals below are therefore finite",
  l.3908–3910);
* testing `u`'s equation with `T_k(θ)`: `0 = ∫_{|θ|<k} j_u·∇θ`, and
  `∫_{|θ|<k} j_u·∇θ = ∫_{|θ|<k} θ j_w·∇θ + ∫_{|θ|<k} w |∇θ|²` (l.3911–3916);
* testing `w`'s equation with `T_k(θ)²/2`: `0 = ∫_{|θ|<k} θ j_w·∇θ` (l.3917–3920);
* subtracting, `∫_{|θ|<k} w |∇θ|² = 0` (l.3921–3924), so `∇θ = 0` almost everywhere on
  `{|θ| < k}`, because `w ≥ Λ⁻¹ > 0` (l.3925–3926).
Route: the third admissible-truncations target, the variational conjuncts of `hu` and `hw`,
`asm:standing-b` through `memLp_top_acceleration_of_isPeriodic`, pointwise algebra where
`w ≠ 0`, and `integral_eq_zero_iff_of_nonneg_ae`. -/
theorem IsSelectedLimit.integral_mul_norm_sq_eq_zero {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {u w : Vec n → ℝ} {Du Dw : Vec n → Vec n}
    (hu : IsSelectedLimit b u Du) (hw : IsSelectedLimit b w Dw) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) {k : ℝ} (hk : 0 < k) :
    (MemLp (fun x => Du x + u x • acceleration b x) 2 torusVolume ∧
      MemLp (fun x => Dw x + w x • acceleration b x) 2 torusVolume) ∧
    (∀ᵐ x ∂torusVolume, Du x + u x • acceleration b x =
      (u x / w x) • (Dw x + w x • acceleration b x) +
        w x • ((w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x)) ∧
    (Integrable (fun x => if |u x / w x| < k then
        ⟪Du x + u x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
        torusVolume ∧
      Integrable (fun x => if |u x / w x| < k then (u x / w x) *
        ⟪Dw x + w x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
        torusVolume ∧
      Integrable (fun x => if |u x / w x| < k then
        w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0) torusVolume) ∧
    (0 = ∫ x, (if |u x / w x| < k then
        ⟪Du x + u x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
        ∂torusVolume ∧
      ∫ x, (if |u x / w x| < k then
          ⟪Du x + u x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
          ∂torusVolume =
        (∫ x, (if |u x / w x| < k then (u x / w x) *
          ⟪Dw x + w x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
          ∂torusVolume) +
        ∫ x, (if |u x / w x| < k then
          w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0) ∂torusVolume) ∧
    0 = ∫ x, (if |u x / w x| < k then (u x / w x) *
        ⟪Dw x + w x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
        ∂torusVolume ∧
    ∫ x, (if |u x / w x| < k then
        w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0) ∂torusVolume = 0 ∧
    ∀ᵐ x ∂torusVolume, |u x / w x| < k → (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x = 0 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hc := memLp_top_acceleration_of_isPeriodic hb hb_per
  have hju : MemLp (fun x => Du x + u x • acceleration b x) 2 torusVolume :=
    hu.1.1.2.2.2.1.add (hu.1.1.2.2.1.smul hc)
  have hjw : MemLp (fun x => Dw x + w x • acceleration b x) 2 torusVolume :=
    hw.1.1.2.2.2.1.add (hw.1.1.2.2.1.smul hc)
  obtain ⟨⟨hA, -⟩, ⟨hB, -⟩, -⟩ := IsFirstIntegral.truncate_quotient hu.1 hw.1 hΛ hwΛ hk
  have hwinf : MemLp w ⊤ torusVolume := by
    refine memLp_top_of_bound hw.1.1.2.2.1.aestronglyMeasurable Λ ?_
    filter_upwards [hwΛ] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (inv_pos.2 hΛ0) hx.1)]
    exact hx.2
  have e1 : (fun x => if |u x / w x| < k then
      ⟪Du x + u x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0) =
        fun x => ⟪Du x + u x • acceleration b x,
          if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0⟫ := by
    funext x
    split_ifs <;> simp
  have e2 : (fun x => if |u x / w x| < k then (u x / w x) *
      ⟪Dw x + w x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0) =
        fun x => ⟪Dw x + w x • acceleration b x, if |u x / w x| < k then
          (u x / w x) • ((w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x) else 0⟫ := by
    funext x
    split_ifs <;> simp [real_inner_smul_right]
  have e3 : (fun x => if |u x / w x| < k then
      w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0) =
        fun x => ⟪w x • (if |u x / w x| < k then
          (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0),
          if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0⟫ := by
    funext x
    split_ifs <;> simp [real_inner_smul_left]
  have hwG : MemLp (fun x => w x • (if |u x / w x| < k then
      (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0)) 2 torusVolume :=
    hwinf.smul hA.1.2.2.2.1
  have hI1 := integrable_inner_of_memLp_two hju hA.1.2.2.2.1
  have hI2 := integrable_inner_of_memLp_two hjw hB.1.2.2.2.1
  have hI3 := integrable_inner_of_memLp_two hwG hA.1.2.2.2.1
  rw [← e1] at hI1
  rw [← e2] at hI2
  rw [← e3] at hI3
  have t1 := hu.2.2 _ _ hA
  have t2 := hw.2.2 _ _ hB
  rw [← e1] at t1
  rw [← e2] at t2
  have hdec : ∀ᵐ x ∂torusVolume, Du x + u x • acceleration b x =
      (u x / w x) • (Dw x + w x • acceleration b x) +
        w x • ((w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x) := by
    filter_upwards [hwΛ] with x hx
    have hw0 : w x ≠ 0 := (lt_of_lt_of_le (inv_pos.2 hΛ0) hx.1).ne'
    have h1 : u x / w x * w x = u x := div_mul_cancel₀ _ hw0
    have h2 : w x * (u x / w x ^ 2) = u x / w x := by
      field_simp
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, h1, h2, mul_inv_cancel₀ hw0,
      one_smul]
    abel
  have hsplit : (∫ x, (if |u x / w x| < k then
      ⟪Du x + u x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
        ∂torusVolume) =
      (∫ x, (if |u x / w x| < k then (u x / w x) *
        ⟪Dw x + w x • acceleration b x, (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x⟫ else 0)
        ∂torusVolume) +
      ∫ x, (if |u x / w x| < k then
        w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0) ∂torusVolume := by
    rw [← integral_add hI2 hI3]
    refine integral_congr_ae ?_
    filter_upwards [hdec] with x hx
    split_ifs
    · rw [hx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    · simp
  have h3 : ∫ x, (if |u x / w x| < k then
      w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0) ∂torusVolume = 0 := by
    linarith
  refine ⟨⟨hju, hjw⟩, hdec, ⟨hI1, hI2, hI3⟩, ⟨t1.symm, hsplit⟩, t2.symm, h3, ?_⟩
  have hnn : 0 ≤ᵐ[torusVolume] fun x => if |u x / w x| < k then
      w x * ‖(w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x‖ ^ 2 else 0 := by
    filter_upwards [hwΛ] with x hx
    have hw0 : 0 ≤ w x := (lt_of_lt_of_le (inv_pos.2 hΛ0) hx.1).le
    split_ifs
    · exact mul_nonneg hw0 (sq_nonneg _)
    · exact le_rfl
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hI3).1 h3, hwΛ] with x h0 hx hθ
  have hw0 : 0 < w x := lt_of_lt_of_le (inv_pos.2 hΛ0) hx.1
  simp only [hθ, ite_true, Pi.zero_apply, mul_eq_zero, hw0.ne', false_or, pow_eq_zero_iff,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, norm_eq_zero] at h0
  exact h0

/-- **`#truncation-constant`** (graph node `lem:limit-uniqueness#truncation-constant`,
l.3925–3931): in the setting of `#two-tests`, for every `k > 0`, `∇T_k(θ) = 0` almost everywhere
on the cell (it is `∇θ = 0` on `{|θ| < k}` and vanishes on the complement, l.3927–3928), so
`T_k(θ)` is almost everywhere equal to a constant on `ℝⁿ` (l.3929–3931). Route: `#two-tests`, the
third admissible-truncations target, and `IsPeriodicH1With.exists_ae_eq_const` (the
zero-gradient clause of `ext:poincare-torus`, proved directly, not by the Poincaré inequality the
source names). -/
theorem IsSelectedLimit.exists_truncate_quotient_ae_eq_const {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {u w : Vec n → ℝ} {Du Dw : Vec n → Vec n}
    (hu : IsSelectedLimit b u Du) (hw : IsSelectedLimit b w Dw) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) {k : ℝ} (hk : 0 < k) :
    (∀ᵐ x ∂torusVolume,
      (if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0) = 0) ∧
    ∃ a : ℝ, (fun x => max (-k) (min (u x / w x) k)) =ᵐ[volume] fun _ => a := by
  obtain ⟨-, -, -, -, -, -, h0⟩ :=
    IsSelectedLimit.integral_mul_norm_sq_eq_zero hb hb_per hu hw hΛ hwΛ hk
  obtain ⟨⟨hA, -⟩, -⟩ := IsFirstIntegral.truncate_quotient hu.1 hw.1 hΛ hwΛ hk
  have hG : ∀ᵐ x ∂torusVolume,
      (if |u x / w x| < k then (w x)⁻¹ • Du x - (u x / w x ^ 2) • Dw x else 0) = 0 := by
    filter_upwards [h0] with x hx
    split_ifs with hθ
    · exact hx hθ
    · rfl
  exact ⟨hG, IsPeriodicH1With.exists_ae_eq_const hA.1 hG⟩

/-- **`#quotient-constant`** (graph node `lem:limit-uniqueness#quotient-constant`, l.3933–3938):
in the setting of `#two-tests` (without `k`), there is `k > 0` such that `{|θ| < k}` has positive
measure (l.3933–3934; `θ` is real-valued, so finiteness a.e. is automatic, and the cell has
measure one); the constant value `a` of `T_k(θ)` lies in `(−k, k)` (l.3935–3936); and `θ = a`
almost everywhere on `ℝⁿ` (l.3937–3938). Route: continuity of measure along `{|θ| < m}`,
`m ∈ ℕ` (their union is the whole cell; `volume_unitCube`), `#truncation-constant` at that `k`,
and `T_k(t) ∈ (−k, k)` only when `T_k(t) = t`. -/
theorem IsSelectedLimit.exists_quotient_ae_eq_const {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {u w : Vec n → ℝ} {Du Dw : Vec n → Vec n}
    (hu : IsSelectedLimit b u Du) (hw : IsSelectedLimit b w Dw) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) :
    ∃ k : ℝ, 0 < k ∧ 0 < torusVolume {x | |u x / w x| < k} ∧ ∃ a : ℝ, |a| < k ∧
      (fun x => max (-k) (min (u x / w x) k)) =ᵐ[volume] (fun _ => a) ∧
      (fun x => u x / w x) =ᵐ[volume] fun _ => a := by
  have hcover : (⋃ m : ℕ, {x : Vec n | |u x / w x| < (m : ℝ) + 1}) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨m, hm⟩ := exists_nat_gt |u x / w x|
    exact ⟨m, show |u x / w x| < (m : ℝ) + 1 by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < torusVolume {x : Vec n | |u x / w x| < (m : ℝ) + 1} := by
    by_contra h
    have h0 : ∀ m : ℕ, torusVolume {x : Vec n | |u x / w x| < (m : ℝ) + 1} = 0 :=
      fun m => le_antisymm (not_lt.1 fun hm => h ⟨m, hm⟩) zero_le
    have h1 := measure_iUnion_null h0
    rw [hcover, Measure.restrict_apply_univ, volume_unitCube] at h1
    exact one_ne_zero h1
  have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨-, a, ha⟩ :=
    IsSelectedLimit.exists_truncate_quotient_ae_eq_const hb hb_per hu hw hΛ hwΛ hk
  obtain ⟨x₀, hx₀, hTx₀⟩ : ∃ x, |u x / w x| < (m : ℝ) + 1 ∧
      max (-((m : ℝ) + 1)) (min (u x / w x) ((m : ℝ) + 1)) = a := by
    by_contra h
    have hnull := ae_iff.1 (ae_restrict_of_ae (s := unitCube) ha)
    refine hm.ne' (measure_mono_null (fun x hx => ?_) hnull)
    exact fun hx' => h ⟨x, hx, hx'⟩
  have ha_lt : |a| < (m : ℝ) + 1 := by
    rw [← hTx₀, min_eq_left (abs_lt.1 hx₀).2.le, max_eq_right (abs_lt.1 hx₀).1.le]
    exact hx₀
  refine ⟨(m : ℝ) + 1, hk, hm, a, ha_lt, ha, ?_⟩
  filter_upwards [ha] with x hx
  have hx' : max (-((m : ℝ) + 1)) (min (u x / w x) ((m : ℝ) + 1)) = a := hx
  rcases lt_or_ge (u x / w x) ((m : ℝ) + 1) with h1 | h1
  · rcases lt_or_ge (-((m : ℝ) + 1)) (u x / w x) with h2 | h2
    · rwa [min_eq_left h1.le, max_eq_right h2.le] at hx'
    · rw [min_eq_left h1.le, max_eq_left h2] at hx'
      rw [← hx', abs_neg, abs_of_pos hk] at ha_lt
      exact absurd ha_lt (lt_irrefl _)
  · rw [min_eq_right h1, max_eq_right (by linarith)] at hx'
    rw [← hx', abs_of_pos hk] at ha_lt
    exact absurd ha_lt (lt_irrefl _)

/-- **`lem:limit-uniqueness`** (graph node `lem:limit-uniqueness`, statement l.3835–3843, proof
l.3845–3940): if `u, w ∈ 𝓘_b` both solve `eq:selected-limit-variational` and
`Λ⁻¹ ≤ w ≤ Λ` almost everywhere on the cell for a constant `Λ ≥ 1`, then `u = w` in `H¹`: almost
everywhere on `ℝⁿ`, with their weak gradients. No sign or bound is imposed on `u` (l.3846).
Route: `#quotient-constant` gives `u = a w` almost everywhere; the masses `∫ u = ∫ w = 1` force
`a = 1` (l.3939); `IsPeriodicH1With.grad_ae_eq_of_ae_eq` gives the gradients. -/
theorem IsSelectedLimit.ae_eq_of_ae_bounds {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {u w : Vec n → ℝ} {Du Dw : Vec n → Vec n}
    (hu : IsSelectedLimit b u Du) (hw : IsSelectedLimit b w Dw) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hwΛ : ∀ᵐ x ∂torusVolume, Λ⁻¹ ≤ w x ∧ w x ≤ Λ) :
    u =ᵐ[volume] w ∧ Du =ᵐ[volume] Dw := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨k, -, -, a, -, -, hθ⟩ :=
    IsSelectedLimit.exists_quotient_ae_eq_const hb hb_per hu hw hΛ hwΛ
  have hua : u =ᵐ[torusVolume] fun x => a * w x := by
    filter_upwards [ae_restrict_of_ae (s := unitCube) hθ, hwΛ] with x hx hwx
    have hx' : u x / w x = a := hx
    rw [← hx', div_mul_cancel₀ _ (lt_of_lt_of_le (inv_pos.2 hΛ0) hwx.1).ne']
  have ha1 : a = 1 := by
    have h1 := hu.2.1
    rw [integral_congr_ae hua, integral_const_mul, hw.2.1, mul_one] at h1
    exact h1
  have huw : u =ᵐ[torusVolume] w := by
    filter_upwards [hua] with x hx
    rw [hx, ha1, one_mul]
  exact ⟨ae_of_ae_torusVolume (P := fun x => u x = w x)
    (fun z x => by simp only [hu.1.1.1 z x, hw.1.1.1 z x]) huw,
    IsPeriodicH1With.grad_ae_eq_of_ae_eq hu.1.1 hw.1.1 huw⟩

end StationaryKFP
