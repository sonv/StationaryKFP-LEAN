/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Torus.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Fixed-`ε` bounds and admissible test functions for the stationary density

Graph node `thm:stationary-bounds#fixed-eps-regularity` of `main-ndim-projection.tex` (commit
`1f1676f`, l.1662–1665): at each fixed `ε > 0`, the normalized solution
`u = u_ε` of `eq:stationary-approx` (l.228–231) is smooth and positive, "in particular, `u` is
bounded above and below for each fixed `ε`, and all the test functions used below are admissible".
For smooth periodic `b`, `ε > 0` and a normalized smooth solution `u` this module proves:
* `IsCorrectedStationaryDensity.exists_pos_le_and_le`: there are constants `0 < m` and `M`, which
  may depend on `ε`, with `m ≤ u ≤ M` on `ℝⁿ`;
* `IsCorrectedStationaryDensity.contDiff_comp`: for every `k ≤ ∞` and every `Φ` that is `C^k` on
  `(0, ∞)`, the test function `Φ(u)` is `C^k` and periodic; for instance `log u` and the powers
  of `u` of either sign.

The smoothness and the periodicity of `u` are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity is the proved
`IsCorrectedStationaryDensity.pos` (the Kato–Hopf route). The bounds follow because a
continuous periodic function is bounded (`IsPeriodic.exists_norm_le`: it takes all its values on
the compact closed unit cube), applied to `u` and to the continuous periodic function `1/u`.
Nothing here assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity,
or the existence or uniqueness of the solution: the solution `u` is given.
-/

public section

open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- **Fixed-`ε` bounds** (graph node `thm:stationary-bounds#fixed-eps-regularity`,
`main-ndim-projection.tex` l.1662–1665: "`u` is bounded above and below for each fixed `ε`"): for
smooth periodic `b` and `ε > 0`, a normalized smooth solution `u` of `eq:stationary-approx` is
bounded above and below by positive constants, which may depend on `ε`: there are `m > 0` and `M`
with `m ≤ u x ≤ M` for every `x`. -/
theorem IsCorrectedStationaryDensity.exists_pos_le_and_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x, m ≤ u x ∧ u x ≤ M := by
  have hpos : ∀ x, 0 < u x := hu.pos hb hb_per hε
  have hcont : Continuous u := hu.1.continuous
  -- `u` is bounded above, and so is the continuous periodic function `1 / u`
  obtain ⟨M, hM⟩ := hu.2.1.exists_norm_le hcont
  have hinv_per : IsPeriodic fun x => (u x)⁻¹ := fun z x => by
    simp only [hu.2.1 z x]
  obtain ⟨C, hC⟩ := hinv_per.exists_norm_le (hcont.inv₀ fun x => (hpos x).ne')
  have hCx : ∀ x, (u x)⁻¹ ≤ C := fun x => by
    simpa [abs_of_pos (hpos x)] using hC x
  have hC0 : 0 < C := (inv_pos.2 (hpos 0)).trans_le (hCx 0)
  refine ⟨C⁻¹, M, inv_pos.2 hC0, fun x => ⟨inv_le_of_inv_le₀ (hpos x) (hCx x), ?_⟩⟩
  exact (le_abs_self (u x)).trans (by simpa using hM x)

/-- **Admissible test functions** (graph node `thm:stationary-bounds#fixed-eps-regularity`,
`main-ndim-projection.tex` l.1662–1665: "all the test functions used below are admissible"): for
smooth periodic `b`, `ε > 0` and a normalized smooth solution `u` of `eq:stationary-approx`, the
function `Φ(u)` is `C^k` and periodic whenever `Φ` is `C^k` on `(0, ∞)`, for every `k ≤ ∞`; for
instance `log u` and the powers of `u` of either sign. -/
theorem IsCorrectedStationaryDensity.contDiff_comp {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {k : ℕ∞} {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ k Φ (Set.Ioi 0)) :
    ContDiff ℝ k (fun x => Φ (u x)) ∧ IsPeriodic (fun x => Φ (u x)) :=
  ⟨hΦ.comp_contDiff (hu.1.of_le (mod_cast le_top)) (hu.pos hb hb_per hε),
    fun z x => by simp only [hu.2.1 z x]⟩

end StationaryKFP
