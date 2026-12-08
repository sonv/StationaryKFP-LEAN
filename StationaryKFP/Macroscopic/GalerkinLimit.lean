/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
import Mathlib.Analysis.Normed.Group.Tannery
import StationaryKFP.Torus.Lattice

/-!
# The Galerkin limit

The Galerkin step of the existence of `u_ε`. This module proves
`exists_galerkin_solution`: for `ε > 0` and rapidly decaying `cᵢ : ℤⁿ → ℂ` (`i ∈ Fin n`), there
is a nonzero `a : ℤⁿ → ℂ` with `sup_k (1 + |k|)^s |a_k| < ∞` for every `s ∈ ℕ`, with absolutely
convergent sums `Σ_m a_m cᵢ(k − m)`, and with
`Σᵢ 2πi kᵢ Σ_m a_m cᵢ(k − m) − ε Σᵢ (2πi kᵢ)² a_k = 0` for every `k ∈ ℤⁿ`. For
`u = Σ_m a_m e_m` and `Fᵢ = Σ_j cᵢ(j) e_j`, the left side is the `k`-th Fourier coefficient of
`∇·(uF) − εΔu`, the operator of `eq:stationary-approx` (`main-ndim-projection.tex`, commit
`1f1676f`, l.228–231). The module `StationaryKFP.Macroscopic.StationaryExistence` takes for `cᵢ`
the coefficients of the corrected drift `F = b − ε (D_x b) b` and turns `a` into a smooth
periodic solution. This module itself works in pure sequence space, with no Fourier analysis: it
uses only the decay predicate `IsRapidDecay` of `StationaryKFP.Torus.FourierBasic`,
`|k| = ‖latticeVec k‖`, and the boxes `box N` of `StationaryKFP.Torus.Lattice`.

This module is infrastructure, with no graph node of its own: it is the existence step of the
Galerkin route for the node `sec:intro.stationary-densities#approx-positive` (l.233–236). The
Fourier layer (`StationaryKFP.Torus.FourierBasic`, `FourierCoefficients`, `FourierUniqueness` and
`FourierSeries`) and this Galerkin limit are the Lean-only route "Fredholm or Galerkin existence
for the `u` companion" of ruling R6. They replace the Krein–Rutman theorem and elliptic
regularity cited at l.232–237, and nothing assumes either. On the Lean route this module replaces
the Krein–Rutman theorem cited at l.235: it gives a nonzero solution, and
`StationaryKFP.Macroscopic.StationaryExistence` gets the sign and the normalization from the
Kato–Hopf route.

## The proof

1. **Rank count.** On the box `Λ_N = box N` the truncated system has `|Λ_N|` unknowns and only
   the `|Λ_N| − 1` rows `k ≠ 0`, since row `0` vanishes identically (every `kᵢ` is `0`). So it
   has a nonzero solution (`LinearMap.ker_ne_bot_of_finrank_lt`), which is extended by zero and
   normalized to `max_k |a_N(k)| = 1`.
2. **A priori estimate.** For `k ≠ 0` the row `k` gives
   `2πε |k| |a_N(k)| ≤ Σ_m |a_N(m)| φ(k − m)` with `φ = Σᵢ |cᵢ|`. With
   `1 + |k| ≤ (1 + |k − m|)(1 + |m|)` and `1 + |k| ≤ 2|k|`, induction on `s` gives
   `(1 + |k|)^s |a_N(k)| ≤ B_s` for all `N` and `k`, where `B_0 = 1`,
   `B_{s+1} = max(1, (πε)⁻¹ Φ_s B_s)` and `Φ_s = Σ_j (1 + |j|)^s φ(j)`.
3. **Compactness.** The `a_N` lie in the compact set `Set.pi univ (fun _ => closedBall 0 1)` of
   the first-countable space `(Fin n → ℤ) → ℂ`, so a subsequence converges pointwise to some `a`
   (`IsCompact.tendsto_subseq`). The bounds `B_s` pass to `a`, and each row passes to the limit
   by dominated convergence (`tendsto_tsum_of_dominated_convergence`, with the bound
   `|cᵢ(k − m)|`). Finally `a ≠ 0`: a maximizing index `k` of `|a_N|` has `|k| ≤ B_1`, so it lies
   in the box of half-width `⌈B_1⌉`, which does not depend on `N`, and the bound
   `Σ_{k ∈ box ⌈B_1⌉} |a_N(k)| ≥ 1` passes to the limit.
-/

public section

open Filter Topology

namespace StationaryKFP

variable {n : ℕ}

/-! ### The truncated systems -/

/-- `0` lies in every box. -/
private theorem zero_mem_box (N : ℕ) : (0 : Fin n → ℤ) ∈ box N := by
  simp [box]

/-- The truncated Galerkin map: unknowns on `box N`, rows on `box N \ {0}`. -/
private noncomputable def galerkinMap (ε : ℝ) (c : Fin n → (Fin n → ℤ) → ℂ) (N : ℕ) :
    (box (n := n) N → ℂ) →ₗ[ℂ] ((box (n := n) N).erase 0 → ℂ) where
  toFun v k := ∑ i, 2 * Real.pi * Complex.I * ((k : Fin n → ℤ) i : ℂ) *
      ∑ m : box (n := n) N, v m * c i ((k : Fin n → ℤ) - m) -
    (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * ((k : Fin n → ℤ) i : ℂ)) ^ 2 *
      v ⟨k, Finset.mem_of_mem_erase k.2⟩
  map_add' v w := by
    funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' r v := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    ring_nf
    simp only [Finset.mul_sum]
    ring_nf

/-- **The rank count**: the truncated map has more unknowns than rows, so it has a nonzero
kernel vector. -/
private theorem exists_ne_zero_galerkinMap_eq_zero (ε : ℝ) (c : Fin n → (Fin n → ℤ) → ℂ) (N : ℕ) :
    ∃ v : box (n := n) N → ℂ, v ≠ 0 ∧ galerkinMap ε c N v = 0 := by
  have hcard : 0 < (box (n := n) N).card := Finset.card_pos.2 ⟨0, zero_mem_box N⟩
  have hlt : Module.finrank ℂ ((box (n := n) N).erase 0 → ℂ) <
      Module.finrank ℂ (box (n := n) N → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (zero_mem_box N)]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := galerkinMap ε c N) hlt)
  exact ⟨v, hv0, hv⟩

/-- **The truncated solution**, normalized: supported in `box N`, `‖a‖_∞ = 1` (attained), and the
rows `k ∈ box N` of the equation hold. -/
private theorem exists_truncated_solution (ε : ℝ) (c : Fin n → (Fin n → ℤ) → ℂ) (N : ℕ) :
    ∃ a : (Fin n → ℤ) → ℂ, (∀ m, m ∉ box N → a m = 0) ∧ (∀ m, ‖a m‖ ≤ 1) ∧
      (∃ m₀, ‖a m₀‖ = 1) ∧
      ∀ k ∈ box N, ∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) * ∑' m, a m * c i (k - m) -
        (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * a k = 0 := by
  classical
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_galerkinMap_eq_zero ε c N
  have : Nonempty (box (n := n) N) := ⟨⟨0, zero_mem_box N⟩⟩
  obtain ⟨m₀, hm₀⟩ := Finite.exists_max fun m => ‖v m‖
  have hpos : 0 < ‖v m₀‖ := by
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hv0
    exact (norm_pos_iff.2 hm).trans_le (hm₀ m)
  set r : ℂ := ((‖v m₀‖ : ℝ) : ℂ)⁻¹ with hr
  let a : (Fin n → ℤ) → ℂ := fun m => if h : m ∈ box N then r * v ⟨m, h⟩ else 0
  have ha_out : ∀ m, m ∉ box N → a m = 0 := fun m hm => dite_eq_right_iff.2 fun h => absurd h hm
  have ha_in : ∀ m (h : m ∈ box N), a m = r * v ⟨m, h⟩ := fun m h => by simp [a, h]
  have hnr : ‖r‖ = ‖v m₀‖⁻¹ := by
    rw [hr, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨a, ha_out, fun m => ?_, ⟨m₀, ?_⟩, fun k hk => ?_⟩
  · by_cases h : m ∈ box N
    · rw [ha_in m h, norm_mul, hnr]
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hm₀ ⟨m, h⟩
    · rw [ha_out m h, norm_zero]
      exact zero_le_one
  · rw [ha_in m₀ m₀.2, norm_mul, hnr]
    exact inv_mul_cancel₀ hpos.ne'
  · -- the tsums are finite sums over the box
    have hts : ∀ i, ∑' m, a m * c i (k - m) = r * ∑ m : box (n := n) N, v m * c i (k - m) := by
      intro i
      rw [tsum_eq_sum (s := box N) (fun m hm => by rw [ha_out m hm, zero_mul])]
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (box N)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ha_in m m.2]
      ring
    simp only [hts]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hrow := congrFun hv ⟨k, Finset.mem_erase.2 ⟨hk0, hk⟩⟩
      simp only [galerkinMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hrow
      rw [ha_in k hk]
      calc _ = r * (∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) *
              ∑ m : box (n := n) N, v m * c i (k - m) -
            (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * v ⟨k, hk⟩) := by
            rw [mul_sub]
            congr 1
            · rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hrow, mul_zero]

/-! ### Lattice facts -/

/-- `|kᵢ| ≤ |k|`. -/
private theorem abs_le_norm_latticeVec (k : Fin n → ℤ) (i : Fin n) :
    |(k i : ℝ)| ≤ ‖latticeVec k‖ := by
  have := PiLp.norm_apply_le (latticeVec k) i
  simpa [latticeVec, Real.norm_eq_abs] using this

/-- `|k| ≥ 1` for `k ≠ 0`. -/
private theorem one_le_norm_latticeVec {k : Fin n → ℤ} (hk : k ≠ 0) : 1 ≤ ‖latticeVec k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h1 : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
  have h2 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast h1
  exact h2.trans (abs_le_norm_latticeVec k i)

/-- The weight is submultiplicative: `1 + |k| ≤ (1 + |k − m|)(1 + |m|)`. -/
private theorem one_add_norm_latticeVec_le (k m : Fin n → ℤ) :
    1 + ‖latticeVec k‖ ≤ (1 + ‖latticeVec (k - m)‖) * (1 + ‖latticeVec m‖) := by
  have h : ‖latticeVec k‖ ≤ ‖latticeVec (k - m)‖ + ‖latticeVec m‖ := by
    rw [show k = (k - m) + m by abel, latticeVec_add]
    simp only [add_sub_cancel_right]
    exact norm_add_le _ _
  have hp := mul_nonneg (norm_nonneg (latticeVec (k - m))) (norm_nonneg (latticeVec m))
  calc 1 + ‖latticeVec k‖ ≤ 1 + ‖latticeVec (k - m)‖ + ‖latticeVec m‖ +
        ‖latticeVec (k - m)‖ * ‖latticeVec m‖ := by linarith
    _ = (1 + ‖latticeVec (k - m)‖) * (1 + ‖latticeVec m‖) := by ring

/-- `Σᵢ kᵢ² = |k|²`. -/
private theorem sum_sq_eq_norm_sq (k : Fin n → ℤ) : ∑ i, (k i : ℝ) ^ 2 = ‖latticeVec k‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The boxes increase with their half-width. -/
private theorem box_mono {N M : ℕ} (h : N ≤ M) : box (n := n) N ⊆ box M := by
  intro k hk
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  intro i
  have := hk i
  constructor <;> omega

/-- If `|k| ≤ R`, then `k` lies in the box of half-width `⌈R⌉`. -/
private theorem mem_box_of_norm_latticeVec_le (k : Fin n → ℤ) {R : ℝ} (h : ‖latticeVec k‖ ≤ R) :
    k ∈ box ⌈R⌉₊ := by
  have := mem_box_of_norm_le (x := (0 : Vec n)) (z := k) (A := 0) (ρ := R) (by simp)
    (by simpa using h)
  simpa using this

/-! ### The weights -/

/-- `φ(j) = Σᵢ |cᵢ(j)|`. -/
private noncomputable def phi (c : Fin n → (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) : ℝ := ∑ i, ‖c i j‖

/-- `φ ≥ 0`. -/
private theorem phi_nonneg (c : Fin n → (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) : 0 ≤ phi c j :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The weighted sums of `φ` converge: `Σ_j (1 + |j|)^s φ(j) < ∞`. -/
private theorem summable_weight_phi {c : Fin n → (Fin n → ℤ) → ℂ} (hc : ∀ i, IsRapidDecay (c i))
    (s : ℕ) : Summable fun j => (1 + ‖latticeVec j‖) ^ s * phi c j := by
  have h := summable_sum (s := Finset.univ) fun i _ => hc i s
  refine h.congr fun j => ?_
  simp only [phi, Finset.mul_sum]

/-- `Φ_s = Σ_j (1 + |j|)^s φ(j)`. -/
private noncomputable def bigPhi (c : Fin n → (Fin n → ℤ) → ℂ) (s : ℕ) : ℝ :=
  ∑' j, (1 + ‖latticeVec j‖) ^ s * phi c j

/-- `Φ_s ≥ 0`. -/
private theorem bigPhi_nonneg (c : Fin n → (Fin n → ℤ) → ℂ) (s : ℕ) : 0 ≤ bigPhi c s :=
  tsum_nonneg fun j => mul_nonneg (by positivity) (phi_nonneg c j)

/-- The uniform bounds `B_0 = 1`, `B_{s+1} = max(1, (πε)⁻¹ Φ_s B_s)`. -/
private noncomputable def bnd (ε : ℝ) (c : Fin n → (Fin n → ℤ) → ℂ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => max 1 ((Real.pi * ε)⁻¹ * bigPhi c s * bnd ε c s)

/-- `B_s ≥ 1`. -/
private theorem one_le_bnd (ε : ℝ) (c : Fin n → (Fin n → ℤ) → ℂ) (s : ℕ) : 1 ≤ bnd ε c s := by
  cases s with
  | zero => exact le_rfl
  | succ s => exact le_max_left _ _

/-- The row `k` of the coefficient equation:
`Σᵢ 2πi kᵢ Σ_m a_m cᵢ(k − m) − ε Σᵢ (2πi kᵢ)² a_k = 0`. -/
private def Row (ε : ℝ) (c : Fin n → (Fin n → ℤ) → ℂ) (a : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) :
    Prop :=
  ∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) * ∑' m, a m * c i (k - m) -
    (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * a k = 0

/-- `Σ_m |cᵢ(k − m)| < ∞`. -/
private theorem summable_norm_shift {c : Fin n → (Fin n → ℤ) → ℂ} (hc : ∀ i, IsRapidDecay (c i))
    (i : Fin n) (k : Fin n → ℤ) : Summable fun m => ‖c i (k - m)‖ := by
  have h0 : Summable fun j => ‖c i j‖ := by simpa using hc i 0
  exact (Equiv.subLeft k).summable_iff.2 h0

/-! ### The a priori estimate -/

/-- **The row estimate**: `2πε |k| |a_k| ≤ Σ_m |a_m| φ(k − m)` for `k ≠ 0`. -/
private theorem row_estimate {ε : ℝ} (hε : 0 < ε) {c : Fin n → (Fin n → ℤ) → ℂ}
    {a : (Fin n → ℤ) → ℂ} {k : Fin n → ℤ} (hk : k ≠ 0)
    (hsum : ∀ i, Summable fun m => ‖a m‖ * ‖c i (k - m)‖) (hrow : Row ε c a k) :
    2 * Real.pi * ε * ‖latticeVec k‖ * ‖a k‖ ≤ ∑' m, ‖a m‖ * phi c (k - m) := by
  have hk1 := one_le_norm_latticeVec hk
  set S : Fin n → ℂ := fun i => ∑' m, a m * c i (k - m)
  have h1 : ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 =
      ((-(4 * Real.pi ^ 2 * ‖latticeVec k‖ ^ 2) : ℝ) : ℂ) := by
    rw [← sum_sq_eq_norm_sq]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k i : ℂ) ^ 2) * Complex.I_sq
  have h2 : ((ε * (4 * Real.pi ^ 2 * ‖latticeVec k‖ ^ 2) : ℝ) : ℂ) * a k =
      -∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) * S i := by
    unfold Row at hrow
    rw [← Finset.sum_mul, h1] at hrow
    push_cast at hrow ⊢
    linear_combination hrow
  have hS_le : ∀ i, ‖S i‖ ≤ ∑' m, ‖a m‖ * ‖c i (k - m)‖ := by
    intro i
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa only [norm_mul] using hsum i
    · simp only [norm_mul]
  have h3 : ε * (4 * Real.pi ^ 2 * ‖latticeVec k‖ ^ 2) * ‖a k‖ ≤
      2 * Real.pi * ‖latticeVec k‖ * ∑ i, ∑' m, ‖a m‖ * ‖c i (k - m)‖ := by
    have := congrArg norm h2
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul]
    have hn : ‖2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)‖ = 2 * Real.pi * |(k i : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_intCast]
      ring
    rw [hn]
    have hki := abs_le_norm_latticeVec k i
    have hSi := hS_le i
    have hpos : 0 ≤ ‖S i‖ := norm_nonneg _
    calc 2 * Real.pi * |(k i : ℝ)| * ‖S i‖ ≤ 2 * Real.pi * ‖latticeVec k‖ * ‖S i‖ := by
          gcongr
      _ ≤ 2 * Real.pi * ‖latticeVec k‖ * ∑' m, ‖a m‖ * ‖c i (k - m)‖ := by
          gcongr
  have h4 : ∑ i, ∑' m, ‖a m‖ * ‖c i (k - m)‖ = ∑' m, ‖a m‖ * phi c (k - m) := by
    rw [← Summable.tsum_finsetSum fun i _ => hsum i]
    congr 1
    funext m
    simp only [phi, Finset.mul_sum]
  rw [h4] at h3
  have hpk : 0 < 2 * Real.pi * ‖latticeVec k‖ := by positivity
  have : 2 * Real.pi * ‖latticeVec k‖ * (2 * Real.pi * ε * ‖latticeVec k‖ * ‖a k‖) ≤
      2 * Real.pi * ‖latticeVec k‖ * ∑' m, ‖a m‖ * phi c (k - m) :=
    calc _ = ε * (4 * Real.pi ^ 2 * ‖latticeVec k‖ ^ 2) * ‖a k‖ := by ring
      _ ≤ _ := h3
  exact le_of_mul_le_mul_left this hpk

/-- **The uniform bound** `(1 + |k|)^s |a_k| ≤ B_s`, by induction on `s`, for every normalized
truncated solution, whatever the half-width `N` of its box. -/
private theorem uniform_bound {ε : ℝ} (hε : 0 < ε) {c : Fin n → (Fin n → ℤ) → ℂ}
    (hc : ∀ i, IsRapidDecay (c i)) {a : (Fin n → ℤ) → ℂ} {N : ℕ}
    (hout : ∀ m, m ∉ box N → a m = 0) (h1 : ∀ m, ‖a m‖ ≤ 1)
    (hrow : ∀ k ∈ box N, Row ε c a k) :
    ∀ s k, (1 + ‖latticeVec k‖) ^ s * ‖a k‖ ≤ bnd ε c s := by
  intro s
  induction s with
  | zero => intro k; simpa [bnd] using h1 k
  | succ s ih =>
    intro k
    have hB1 := one_le_bnd ε c (s + 1)
    by_cases hkN : k ∈ box N
    swap
    · rw [hout k hkN, norm_zero, mul_zero]
      linarith
    by_cases hk0 : k = 0
    · subst hk0
      have : ‖latticeVec (0 : Fin n → ℤ)‖ = 0 := by
        rw [norm_eq_zero]; ext i; simp [latticeVec]
      rw [this, add_zero, one_pow, one_mul]
      exact (h1 0).trans hB1
    have hk1 := one_le_norm_latticeVec hk0
    have hsum : ∀ i, Summable fun m => ‖a m‖ * ‖c i (k - m)‖ := fun i =>
      Summable.of_nonneg_of_le (fun m => by positivity)
        (fun m => mul_le_of_le_one_left (norm_nonneg _) (h1 m)) (summable_norm_shift hc i k)
    have hrk := row_estimate hε hk0 hsum (hrow k hkN)
    -- the weighted sum
    have hws : Summable fun m => (1 + ‖latticeVec (k - m)‖) ^ s * phi c (k - m) := by
      have h := (Equiv.subLeft k).summable_iff
        (f := fun j => (1 + ‖latticeVec j‖) ^ s * phi c j) |>.2 (summable_weight_phi hc s)
      exact h
    have hterm : ∀ m, (1 + ‖latticeVec k‖) ^ s * (‖a m‖ * phi c (k - m)) ≤
        bnd ε c s * ((1 + ‖latticeVec (k - m)‖) ^ s * phi c (k - m)) := by
      intro m
      have hpk := one_add_norm_latticeVec_le k m
      have hp : (1 + ‖latticeVec k‖) ^ s ≤
          (1 + ‖latticeVec (k - m)‖) ^ s * (1 + ‖latticeVec m‖) ^ s := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hpk s
      have hm := ih m
      have hφ := phi_nonneg c (k - m)
      calc (1 + ‖latticeVec k‖) ^ s * (‖a m‖ * phi c (k - m))
          ≤ (1 + ‖latticeVec (k - m)‖) ^ s * (1 + ‖latticeVec m‖) ^ s *
              (‖a m‖ * phi c (k - m)) := by gcongr
        _ = ((1 + ‖latticeVec m‖) ^ s * ‖a m‖) *
              ((1 + ‖latticeVec (k - m)‖) ^ s * phi c (k - m)) := by ring
        _ ≤ bnd ε c s * ((1 + ‖latticeVec (k - m)‖) ^ s * phi c (k - m)) := by
            gcongr
    have hsum2 : Summable fun m => ‖a m‖ * phi c (k - m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (phi_nonneg c _))
        (fun m => mul_le_of_le_one_left (phi_nonneg c _) (h1 m))
        (by
          have h := (Equiv.subLeft k).summable_iff (f := fun j => phi c j) |>.2
            (by simpa using summable_weight_phi hc 0)
          exact h)
    have hT : (1 + ‖latticeVec k‖) ^ s * ∑' m, ‖a m‖ * phi c (k - m) ≤
        bnd ε c s * bigPhi c s := by
      rw [← tsum_mul_left, bigPhi, ← tsum_mul_left]
      have he : ∑' j, bnd ε c s * ((1 + ‖latticeVec j‖) ^ s * phi c j) =
          ∑' m, bnd ε c s * ((1 + ‖latticeVec (k - m)‖) ^ s * phi c (k - m)) :=
        ((Equiv.subLeft k).tsum_eq
          (fun j => bnd ε c s * ((1 + ‖latticeVec j‖) ^ s * phi c j))).symm
      rw [he]
      exact Summable.tsum_le_tsum hterm (hsum2.mul_left _) (hws.mul_left _)
    have hpe : 0 < Real.pi * ε := by positivity
    calc (1 + ‖latticeVec k‖) ^ (s + 1) * ‖a k‖
        = (1 + ‖latticeVec k‖) ^ s * ((1 + ‖latticeVec k‖) * ‖a k‖) := by ring
      _ ≤ (1 + ‖latticeVec k‖) ^ s * (2 * ‖latticeVec k‖ * ‖a k‖) := by
          gcongr
          linarith
      _ ≤ (1 + ‖latticeVec k‖) ^ s * ((Real.pi * ε)⁻¹ * ∑' m, ‖a m‖ * phi c (k - m)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_inv_mul_iff₀ hpe]
          linarith
      _ = (Real.pi * ε)⁻¹ * ((1 + ‖latticeVec k‖) ^ s * ∑' m, ‖a m‖ * phi c (k - m)) := by
          ring
      _ ≤ (Real.pi * ε)⁻¹ * (bnd ε c s * bigPhi c s) := by gcongr
      _ = (Real.pi * ε)⁻¹ * bigPhi c s * bnd ε c s := by ring
      _ ≤ bnd ε c (s + 1) := le_max_right _ _

/-! ### The limit -/

/-- **The Galerkin limit** (infrastructure, no graph node: the existence step of ruling R6's
Galerkin route for `sec:intro.stationary-densities#approx-positive`, which replaces the
Krein–Rutman theorem cited at l.235). For `ε > 0` and rapidly decaying `cᵢ : ℤⁿ → ℂ`
(`i ∈ Fin n`) there is a nonzero `a : ℤⁿ → ℂ` with `sup_k (1 + |k|)^s |a_k| < ∞` for every
`s ∈ ℕ`, with absolutely convergent sums `Σ_m a_m cᵢ(k − m)`, and with
`Σᵢ 2πi kᵢ Σ_m a_m cᵢ(k − m) − ε Σᵢ (2πi kᵢ)² a_k = 0` for every `k`. For
`u = Σ_m a_m e_m` and `Fᵢ = Σ_j cᵢ(j) e_j` the left side is the `k`-th coefficient of
`∇·(uF) − εΔu`.

Route. (1) On `Λ_N = box N` the truncated system has `|Λ_N|` unknowns and only the
`|Λ_N| − 1` rows `k ≠ 0` (row `0` vanishes identically), so it has a nonzero solution
(`LinearMap.ker_ne_bot_of_finrank_lt`); extend it by zero and normalize `max_k |a_N(k)| = 1`.
(2) For `k ≠ 0`, `|k| ≥ 1` and the equation give `|k| |a_N(k)| ≤ (2πε)⁻¹ Σ_m φ(k − m) |a_N(m)|`
with `φ = Σᵢ |cᵢ|`; with `1 + |k| ≤ (1 + |k − m|)(1 + |m|)`,
`M_{s+1} ≤ max(1, (πε)⁻¹ Φ_s M_s)` for `M_s = sup_k (1 + |k|)^s |a_N(k)|` and
`Φ_s = Σ_j (1 + |j|)^s φ(j)`, uniformly in `N`. (3) `a_N` lies in the compact
`Set.pi univ (fun _ => closedBall 0 1)` of the first-countable `(Fin n → ℤ) → ℂ`, so
`IsCompact.tendsto_subseq` gives a pointwise limit `a`; the weighted bounds pass to it, the rows
pass by `tendsto_tsum_of_dominated_convergence` (dominated by `|cᵢ(k − m)|`), and `a ≠ 0`
because the maximizing index of `|a_N|` stays in the box of half-width `⌈M_1⌉`.

In the proof, the bounds of (2) are the constants `B_0 = 1`, `B_{s+1} = max(1, (πε)⁻¹ Φ_s B_s)`,
which do not depend on `N`: `M_s ≤ B_s` for every `N`, and the box in (3) is the box of
half-width `⌈B_1⌉`, which contains `box ⌈M_1⌉` for every `N`. -/
theorem exists_galerkin_solution {ε : ℝ} (hε : 0 < ε) {c : Fin n → (Fin n → ℤ) → ℂ}
    (hc : ∀ i, IsRapidDecay (c i)) :
    ∃ a : (Fin n → ℤ) → ℂ, a ≠ 0 ∧
      (∀ s : ℕ, ∃ C, ∀ k, (1 + ‖latticeVec k‖) ^ s * ‖a k‖ ≤ C) ∧
      (∀ i k, Summable fun m => a m * c i (k - m)) ∧
      ∀ k, ∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) * ∑' m, a m * c i (k - m) -
        (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * a k = 0 := by
  choose A hAout hA1 hAmax hArow using fun N => exists_truncated_solution ε c N
  have hB : ∀ N s k, (1 + ‖latticeVec k‖) ^ s * ‖A N k‖ ≤ bnd ε c s := fun N =>
    uniform_bound hε hc (hAout N) (hA1 N) (hArow N)
  set K : Set ((Fin n → ℤ) → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hAK : ∀ N, A N ∈ K := fun N m _ => mem_closedBall_zero_iff.2 (hA1 N m)
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq hAK
  have hlim' : ∀ m, Tendsto (fun j => A (φ j) m) atTop (𝓝 (a m)) := tendsto_pi_nhds.1 hlim
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => mem_closedBall_zero_iff.1 (haK m (Set.mem_univ _))
  have ha_bnd : ∀ s k, (1 + ‖latticeVec k‖) ^ s * ‖a k‖ ≤ bnd ε c s := fun s k =>
    le_of_tendsto' (((hlim' k).norm).const_mul _) fun j => hB (φ j) s k
  refine ⟨a, ?_, fun s => ⟨_, ha_bnd s⟩, fun i k => ?_, fun k => ?_⟩
  · -- `a ≠ 0`: the maximizers stay in a fixed box
    set K₀ := ⌈bnd ε c 1⌉₊
    have hmax : ∀ N, 1 ≤ ∑ m ∈ box K₀, ‖A N m‖ := by
      intro N
      obtain ⟨m₀, hm₀⟩ := hAmax N
      have h := hB N 1 m₀
      rw [hm₀, pow_one, mul_one] at h
      have hm₀K : m₀ ∈ box (n := n) K₀ := mem_box_of_norm_latticeVec_le m₀ (by linarith)
      rw [← hm₀]
      exact Finset.single_le_sum (f := fun m => ‖A N m‖) (fun m _ => norm_nonneg _) hm₀K
    have hls : Tendsto (fun j => ∑ m ∈ box K₀, ‖A (φ j) m‖) atTop
        (𝓝 (∑ m ∈ box K₀, ‖a m‖)) :=
      tendsto_finsetSum _ fun m _ => (hlim' m).norm
    have h1 : 1 ≤ ∑ m ∈ box (n := n) K₀, ‖a m‖ := ge_of_tendsto' hls fun j => hmax (φ j)
    intro ha0
    rw [ha0] at h1
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero] at h1
    linarith
  · exact Summable.of_norm_bounded (summable_norm_shift hc i k) fun m => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 m)
  · -- the rows pass to the limit
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, k ∈ box (n := n) N₀ :=
      ⟨_, mem_box_of_norm_latticeVec_le k le_rfl⟩
    have hev : ∀ᶠ j in atTop, Row ε c (A (φ j)) k :=
      eventually_atTop.2 ⟨N₀, fun j hj =>
        hArow (φ j) k (box_mono (hj.trans (hφ.id_le j)) hN₀)⟩
    have hT : ∀ i, Tendsto (fun j => ∑' m, A (φ j) m * c i (k - m)) atTop
        (𝓝 (∑' m, a m * c i (k - m))) := fun i =>
      tendsto_tsum_of_dominated_convergence (summable_norm_shift hc i k)
        (fun m => (hlim' m).mul_const _)
        (Eventually.of_forall fun j m => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hA1 _ m))
    have hR : Tendsto (fun j => ∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) *
        ∑' m, A (φ j) m * c i (k - m) -
          (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * A (φ j) k) atTop
        (𝓝 (∑ i, 2 * Real.pi * Complex.I * (k i : ℂ) * ∑' m, a m * c i (k - m) -
          (ε : ℂ) * ∑ i, (2 * Real.pi * Complex.I * (k i : ℂ)) ^ 2 * a k)) :=
      (tendsto_finsetSum _ fun i _ => (hT i).const_mul _).sub
        ((tendsto_finsetSum _ fun i _ => (hlim' k).const_mul _).const_mul _)
    exact tendsto_nhds_unique_of_eventuallyEq hR tendsto_const_nhds hev

end StationaryKFP
