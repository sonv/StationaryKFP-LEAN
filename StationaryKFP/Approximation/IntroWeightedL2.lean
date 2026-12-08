/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.IntroStructure
import StationaryKFP.Approximation.WeightedSplitting
import StationaryKFP.Kinetic.ConstantFlowUniqueness
import StationaryKFP.Torus.H1

/-!
# Theorem 1.1 in the library: the weighted `L²` approximation

This module formalizes Theorem `thm:intro-weighted-L2` of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.285–306, proof l.3727–3742) as a library
theorem, with its upper and lower bounds:

- `torusL2Norm_le_h1Norm` (infrastructure, no graph node): `‖w‖_{L²} ≤ ‖w‖_{H¹}` for the norm
  `‖w‖²_{H¹} = ‖w‖²_{L²} + ‖∇ₓw‖²_{L²}` of l.648–652. It is the implicit edge of
  `thm:intro-weighted-L2#upper` to `sec:notation#function-spaces` (l.3734–3735), and a public copy
  of the private helper of `Torus/OperatorBounds`.
- `exists_weightedL2Norm_sub_localMaxwellian_mul_le` (graph node `thm:intro-weighted-L2#upper`,
  `eq:approx-est`, statement l.291–296, proof l.3728–3735). The splitting `eq:intro-splitting`
  with `a = u` (`weightedL2Norm_sub_localMaxwellian_mul_sq`) gives
  `‖ρ − M_b u‖² = ‖m − u‖²_{L²} + ‖ρ − M_b m‖²`. Parts (a) and (b) of `thm:intro-structure`
  (`exists_projection_structure_upper`), with `‖m − u‖_{L²} ≤ ‖m − u‖_{H¹}`, bound each
  term by `(C ε)²`, so the sum is at most `K ε²` with `K = max 1 (2 C²)`. Since `K ≥ 1`,
  `K ε² ≤ (K ε)²`, and taking square roots in `ℝ≥0∞` gives `‖ρ − M_b u‖ ≤ K ε`.
- `exists_ofReal_mul_le_weightedL2Norm_sub_localMaxwellian_mul` (graph node
  `thm:intro-weighted-L2#lower`, `eq:intro-sharp-rate`, statement l.297–303, proof l.3736–3737).
  For non-constant `b`, the splitting gives `‖ρ − M_b m‖² ≤ ‖ρ − M_b u‖²`, and the lower half of
  part (b) (`exists_ofReal_mul_le_weightedL2Norm_sub_marginal`) gives
  `(c ε)² ≤ ‖ρ − M_b m‖²`; taking square roots, `c ε ≤ ‖ρ − M_b u‖`.
- `exists_weighted_L2_approximation` (the root `thm:intro-weighted-L2`): the frozen statement of
  Theorem 1.1 with the same binders, by a case split on whether `b` is constant. For non-constant
  `b`, `ε₀` is the minimum of the thresholds of the two bounds, so one `ε₀` serves both. The
  constant-`b` clause, for every `ε > 0`, is `constant_flow_clause` (graph node
  `thm:intro-weighted-L2#constant-b`, l.304–305, proof l.3738–3741), proved in Lean by an energy
  identity in `𝒮_M` instead of the uniqueness of the two normalized solutions.

The norms are the frozen `torusL2Norm`, `h1Norm` and `weightedL2Norm` (`Defs`), valued in `ℝ≥0∞`.
The edges of both bounds to `thm:intro-structure` are consumed through the library theorems of
`Approximation/IntroStructure`, never through the frozen anchor of Theorem 1.2 or its provider: this
module neither imports nor names a frozen anchor or a provider. The type of
`exists_weighted_L2_approximation` is `==` to the frozen statement of Theorem 1.1 (the comparison of
ruling R7's seal check), and the registered provider is one application of it.

The solution `u` of `eq:stationary-approx` enters only through its hypothesis `hu`. Its smoothness
and periodicity come from the frozen solution class `IsCorrectedStationaryDensity` (`Defs`). Here
the smoothness `hu.1` puts `u` in `L²(𝕋ⁿ)` through its continuity (`memLp_torus_of_continuous`),
the premise `a ∈ L²(𝕋ⁿ)` of the splitting, in place of the edges of both bounds to
`sec:intro.stationary-densities#approx-smooth`; `hu` itself is passed on to the library theorems of
`Approximation/IntroStructure` and to `constant_flow_clause`. The positivity of `u` is not used
here. No target carries the weight premise of `exists_stationary_kinetic_stability`: those library
theorems take `hu` and carry none. Nothing here assumes the Krein–Rutman theorem, the strong maximum
principle, elliptic regularity, or the existence or uniqueness of the solution. Every target
quantifies over every normalized solution `u`, so Theorem 1.1 needs no existence hypothesis, and the
presupposition edge of the root to `sec:intro.stationary-densities#approx-unique` is not consumed.

The density `ρ` enters through `hρ : IsKineticStationaryDensity b ε ρ` and
`hφ : MemSM (centeredProfile b ρ)`, the explicit premise of ruling R1, in place of
`lem:stationary-kinetic-smoothness`; it also discharges the edges of the closure to
`app:weighted-smoothness#phi-in-SM` and `#kfp-unique`. Nothing here
assumes the Hairer–Pavliotis results or the uniqueness of `ρ`.
-/

public section

open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-- **`‖w‖_{L²} ≤ ‖w‖_{H¹}`** (infrastructure, no graph node; the implicit edge of
`thm:intro-weighted-L2#upper` to `sec:notation#function-spaces`, l.3734–3735, with the norm of
l.648–652): for every pair `(w, Dw)`. Public copy of the private helper of `Torus/OperatorBounds`
(also private, primed, in `Torus/WeakCompactness`). A module that imports this one must not
declare a private copy with this name. -/
theorem torusL2Norm_le_h1Norm (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm w ≤ h1Norm w Dw := by
  show torusL2Norm w ≤ (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_self_add

/-- **The upper bound `eq:approx-est`** (graph node `thm:intro-weighted-L2#upper`, statement
l.291–296, proof l.3728–3735): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only
on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized smooth solution `ρ` of
`eq:stationary-kfp` with centered profile in `𝒮_M` (R1), with marginal `m`, and every normalized
smooth solution `u` of `eq:stationary-approx`:
`‖ρ − M_b u‖²_{L²(M_b⁻¹)} = ‖m − u‖²_{L²} + ‖ρ − M_b m‖²_{L²(M_b⁻¹)}` (`eq:intro-splitting` with
`a = u`), the right-hand side is at most `C_b ε²` (parts (a) and (b) of `thm:intro-structure`),
and so `‖ρ − M_b u‖_{L²(M_b⁻¹)} ≤ C_b ε`. -/
theorem exists_weightedL2Norm_sub_localMaxwellian_mul_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) ^ 2 =
            torusL2Norm (fun x => marginal ρ x - u x) ^ 2 +
              weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 ∧
          torusL2Norm (fun x => marginal ρ x - u x) ^ 2 +
              weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 ≤
            ENNReal.ofReal (C * ε ^ 2) ∧
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) ≤
            ENNReal.ofReal (C * ε) := by
  obtain ⟨C, ε₀, hC, hε₀, hε₀1, hup⟩ := exists_projection_structure_upper hn hb hb_per hb_div
  -- one constant for both bounds: `K ≥ 2 C²` for the sum of the squares, `K ≥ 1` for the root
  obtain ⟨K, hK1, hKC⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ^ 2 ≤ K :=
    ⟨max 1 (2 * C ^ 2), le_max_left _ _, le_max_right _ _⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  refine ⟨K, ε₀, hK0, hε₀, hε₀1, fun ε hε hεle ρ u hρ hφ hu => ?_⟩
  obtain ⟨-, hH1, hW⟩ := hup ε hε hεle ρ u hρ hφ hu
  -- `eq:intro-splitting` at `a = u`, which lies in `L²(𝕋ⁿ)` since it is continuous
  have hsplit := weightedL2Norm_sub_localMaxwellian_mul_sq hb hρ hφ
    (memLp_torus_of_continuous hu.1.continuous)
  -- `‖m − u‖_{L²} ≤ ‖m − u‖_{H¹} ≤ C ε`
  have hT : torusL2Norm (fun x => marginal ρ x - u x) ≤ ENNReal.ofReal (C * ε) :=
    (torusL2Norm_le_h1Norm _ _).trans hH1
  have hCε : 0 ≤ C * ε := mul_nonneg hC.le hε.le
  have hsum : torusL2Norm (fun x => marginal ρ x - u x) ^ 2 +
      weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 ≤
        ENNReal.ofReal (K * ε ^ 2) := by
    calc torusL2Norm (fun x => marginal ρ x - u x) ^ 2 +
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2
        ≤ ENNReal.ofReal (C * ε) ^ 2 + ENNReal.ofReal (C * ε) ^ 2 :=
          add_le_add (ENNReal.pow_le_pow_left hT) (ENNReal.pow_le_pow_left hW)
      _ = ENNReal.ofReal (2 * C ^ 2 * ε ^ 2) := by
          rw [← ENNReal.ofReal_pow hCε, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (K * ε ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (sq_nonneg ε))
  refine ⟨hsplit, hsum, ?_⟩
  -- the square root: `‖ρ − M_b u‖² ≤ K ε² ≤ (K ε)²`, since `K ≥ 1`
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [hsplit, ← ENNReal.ofReal_pow (mul_nonneg hK0.le hε.le)]
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  calc K * ε ^ 2 ≤ K * (K * ε ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg hK0.le (sq_nonneg ε)) hK1
    _ = (K * ε) ^ 2 := by ring

/-- **The sharp lower bound `eq:intro-sharp-rate`** (graph node `thm:intro-weighted-L2#lower`,
statement l.297–303, proof l.3736–3737): for `n ≥ 2` and a non-constant `b` there are `c_b' > 0`
and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized
smooth solution `ρ` of `eq:stationary-kfp` with centered profile in `𝒮_M` (R1), with marginal `m`,
and every normalized smooth solution `u` of `eq:stationary-approx`:
`‖ρ − M_b u‖²_{L²(M_b⁻¹)} ≥ ‖ρ − M_b m‖²_{L²(M_b⁻¹)} ≥ (c_b' ε)²`, with the `c_b'` of part (b) of
`thm:intro-structure`, and so `‖ρ − M_b u‖_{L²(M_b⁻¹)} ≥ c_b' ε`. -/
theorem exists_ofReal_mul_le_weightedL2Norm_sub_localMaxwellian_mul (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) (hnc : ¬ ∃ b₀, ∀ x, b x = b₀) :
    ∃ c ε₁ : ℝ, 0 < c ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧
      ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 ≤
            weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) ^ 2 ∧
          ENNReal.ofReal (c * ε) ^ 2 ≤
            weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 ∧
          ENNReal.ofReal (c * ε) ≤
            weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) := by
  obtain ⟨c, ε₁, hc, hε₁, hε₁1, hlow⟩ :=
    exists_ofReal_mul_le_weightedL2Norm_sub_marginal hn hb hb_per hb_div hnc
  refine ⟨c, ε₁, hc, hε₁, hε₁1, fun ε hε hεle ρ u hρ hφ hu => ?_⟩
  -- `eq:intro-splitting` at `a = u`: the second term is at most the whole
  have h₁ : weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 ≤
      weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) ^ 2 := by
    rw [weightedL2Norm_sub_localMaxwellian_mul_sq hb hρ hφ
      (memLp_torus_of_continuous hu.1.continuous)]
    exact le_add_self
  -- the lower half of part (b) of `thm:intro-structure`, squared
  have h₂ : ENNReal.ofReal (c * ε) ^ 2 ≤
      weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ^ 2 :=
    ENNReal.pow_le_pow_left (hlow ε hε hεle ρ u hρ hφ hu)
  exact ⟨h₁, h₂, (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h₂.trans h₁)⟩

/-- **Theorem 1.1, in the library** (the root `thm:intro-weighted-L2`, l.285–306, proof
l.3727–3742): the frozen statement of `weighted_L2_approximation`, with the same binders. For a
smooth divergence-free `b` on `𝕋ⁿ`, `n ≥ 2`, every normalized stationary kinetic density with
centered profile in `𝒮_M` is within `O(ε)` of `M_b u` in `L²(M_b⁻¹)` for every normalized solution
`u` of `eq:stationary-approx`; the rate is sharp for non-constant `b`, with the same `ε₀`; for
constant `b` the error vanishes identically, for every `ε > 0` (`constant_flow_clause`). The
registered provider is one application of this theorem. -/
theorem exists_weighted_L2_approximation (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1) ≤
          ENNReal.ofReal (C * ε)) ∧
      ((¬ ∃ b₀, ∀ x, b x = b₀) → ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u,
        IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
        IsCorrectedStationaryDensity b ε u →
        ENNReal.ofReal (c * ε) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u p.1)) ∧
      ((∃ b₀, ∀ x, b x = b₀) → ∀ ε, 0 < ε → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        ρ = localMaxwellian b ∧ u = (fun _ => 1) ∧
          (fun p => ρ p - localMaxwellian b p * u p.1) = 0) := by
  obtain ⟨C, ε₀, hC, hε₀, -, hup⟩ :=
    exists_weightedL2Norm_sub_localMaxwellian_mul_le hn hb hb_per hb_div
  -- the constant-flow clause, for every `ε > 0`
  have hconst : (∃ b₀, ∀ x, b x = b₀) → ∀ ε, 0 < ε → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
      MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
      ρ = localMaxwellian b ∧ u = (fun _ => 1) ∧
        (fun p => ρ p - localMaxwellian b p * u p.1) = 0 :=
    fun hc ε hε ρ u hρ hφ hu => constant_flow_clause hc hε hρ hφ hu
  by_cases hc : ∃ b₀, ∀ x, b x = b₀
  · -- constant `b`: the lower bound is vacuous
    exact ⟨C, ε₀, hC, hε₀, fun ε hε hεle ρ u hρ hφ hu => (hup ε hε hεle ρ u hρ hφ hu).2.2,
      fun hnc => absurd hc hnc, hconst⟩
  · -- non-constant `b`: one `ε₀` for both bounds
    obtain ⟨c, ε₁, hc0, hε₁, -, hlow⟩ :=
      exists_ofReal_mul_le_weightedL2Norm_sub_localMaxwellian_mul hn hb hb_per hb_div hc
    exact ⟨C, min ε₀ ε₁, hC, lt_min hε₀ hε₁,
      fun ε hε hεle ρ u hρ hφ hu => (hup ε hε (hεle.trans (min_le_left _ _)) ρ u hρ hφ hu).2.2,
      fun _ => ⟨c, hc0, fun ε hε hεle ρ u hρ hφ hu =>
        (hlow ε hε (hεle.trans (min_le_right _ _)) ρ u hρ hφ hu).2.2⟩, hconst⟩

end StationaryKFP
