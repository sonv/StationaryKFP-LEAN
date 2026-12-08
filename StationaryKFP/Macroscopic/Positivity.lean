/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Calculus.HopfLemma
import StationaryKFP.Macroscopic.KatoBound
import StationaryKFP.Macroscopic.WeightedDirichlet
import StationaryKFP.Torus.NodalLemma

/-!
# Positivity and uniqueness of the normalized corrected stationary density

The assembly of **the Kato–Hopf route**, a proof route approved by ruling R6. It proves that every
normalized smooth solution of `eq:stationary-approx` (`main-ndim-projection.tex`, commit `1f1676f`,
l.228–231) is positive, and that it is unique. The source gets both from the Krein–Rutman theorem
and the strong maximum principle, and smoothness from elliptic regularity (l.232–237). The
Kato–Hopf route replaces that argument by three proved steps, Kato's bound
(`StationaryKFP.Macroscopic.KatoBound`), the nodal lemma (`StationaryKFP.Torus.NodalLemma`) and
the Hopf lemma (`StationaryKFP.Calculus.HopfLemma`), and gets uniqueness from the source's own
weighted Dirichlet identity `eq:Leps-dirichlet-identity` (l.2030–2046;
`StationaryKFP.Macroscopic.WeightedDirichlet`).

Write `𝓛 w = ∇·(F w) − ε Δw` (`stationaryCorrectedOperator`), where `F = b − ε (D_x b) b`. Let
`b` be smooth and periodic, `ε > 0`, and `u` a smooth periodic solution of `𝓛 u = 0`.
* Every zero of `u` is a critical point (`gradient_eq_zero_of_stationaryCorrectedOperator_eq_zero`):
  Kato's bound `∫_{𝕋ⁿ} δ|∇u|²/(u² + δ²)^{3/2} ≤ C` holds uniformly in `δ > 0`, and the nodal lemma
  turns it into `∇u = 0` on `{u = 0}`.
* If `u(p) > 0`, then `u > 0` everywhere (`pos_of_stationaryCorrectedOperator_eq_zero`). Otherwise
  the closed set `{u ≤ 0}` has a point `z` nearest to `p`, at a distance `R > 0`. Then `u > 0` in
  the ball `B(p, R)` and `u(z) = 0`. The equation reads `ε Δu + ⟪−F, ∇u⟫ + (−∇·F) u = 0`, so the
  Hopf lemma gives `⟪∇u(z), z − p⟫ < 0`, while the first item gives `∇u(z) = 0`.
* A normalized solution has mass one, so it is positive somewhere, hence everywhere
  (`IsCorrectedStationaryDensity.pos`, l.235–236). This is the content of the frozen anchor
  `StationaryKFP.pos_of_isCorrectedStationaryDensity`, without its hypotheses `2 ≤ n` and
  `∇·b = 0`.
* Two normalized solutions, possibly signed, coincide (`IsCorrectedStationaryDensity.unique`,
  graph node `sec:intro.stationary-densities#approx-unique`, l.232): the first one is positive, so
  the conditional uniqueness `eq_of_isCorrectedStationaryDensity_of_pos` applies.

Nothing here assumes the Krein–Rutman theorem, a maximum principle, elliptic regularity, or an
existence, positivity or uniqueness statement for solutions of `eq:stationary-approx`. The one
positivity hypothesis on a solution that is consumed, that of
`eq_of_isCorrectedStationaryDensity_of_pos`, is discharged by `IsCorrectedStationaryDensity.pos`;
the Hopf lemma's positivity in a ball is discharged by the nearest-point construction.
-/

public section

open MeasureTheory Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- The divergence of a `C¹` vector field is continuous. (A private copy of the helper of
`StationaryKFP.Macroscopic.KatoBound`.) -/
private theorem continuous_divergence {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  have h : ∀ i, Continuous fun x => fderiv ℝ F x (EuclideanSpace.single i 1) := fun i =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp (h i)

/-- **Every zero of a periodic solution is a critical point** (step (a) of the assembly:
Kato's bound and the nodal lemma). For smooth periodic `b`, `ε > 0`
and a smooth periodic solution `u` of `eq:stationary-approx` (`main-ndim-projection.tex`,
l.228–231), `u x = 0` implies `∇u x = 0`: Kato's bound `exists_integral_kato_le` bounds
`∫_{𝕋ⁿ} δ|∇u|²/(u² + δ²)^{3/2}` uniformly in `δ > 0`, and the nodal lemma
`gradient_eq_zero_of_integral_kato_le` turns this bound into `∇u = 0` at every zero of `u`. -/
theorem gradient_eq_zero_of_stationaryCorrectedOperator_eq_zero {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsPeriodic u)
    (heq : ∀ x, stationaryCorrectedOperator b ε u x = 0) {x : Vec n} (hx : u x = 0) :
    ∇ u x = 0 := by
  obtain ⟨C, -, hC⟩ := exists_integral_kato_le hb hb_per hε
  exact gradient_eq_zero_of_integral_kato_le (hu.of_le (by simp)) hu_per (hC u hu hu_per heq) hx

/-- **A periodic solution that is positive at one point is positive everywhere** (step (b) of
the assembly: (a) and the Hopf lemma). For smooth periodic `b`,
`ε > 0` and a smooth periodic solution `u` of `eq:stationary-approx` (`main-ndim-projection.tex`,
l.228–231) with `u p > 0`, `u x > 0` for every `x`. Otherwise the closed set `{u ≤ 0}` is
nonempty and has a point `z` nearest to `p`, at a distance `R > 0`; `u > 0` in the ball
`B(p, R)`, so `u z = 0`. With `F = b − ε (D_x b) b`, the equation reads
`ε Δu + ⟪−F, ∇u⟫ + (−∇·F) u = 0`, and the Hopf lemma `inner_gradient_sub_neg_of_pos_on_ball`
gives `⟪∇u z, z − p⟫ < 0`, while (a) gives `∇u z = 0`. -/
theorem pos_of_stationaryCorrectedOperator_eq_zero {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu_per : IsPeriodic u) (heq : ∀ x, stationaryCorrectedOperator b ε u x = 0) {p : Vec n}
    (hp : 0 < u p) (x : Vec n) : 0 < u x := by
  by_contra hx
  -- the closed set `S = {u ≤ 0}` contains `x` but not `p`, and `z ∈ S` is a point nearest to `p`,
  -- at the distance `R = dist(p, S) > 0`
  set S : Set (Vec n) := {y | u y ≤ 0}
  have hS : IsClosed S := isClosed_le hu.continuous continuous_const
  have hSne : S.Nonempty := ⟨x, not_lt.1 hx⟩
  have hR : 0 < Metric.infDist p S := (hS.notMem_iff_infDist_pos hSne).1 (not_le.2 hp)
  obtain ⟨z, hzS, hzR⟩ := hS.exists_infDist_eq_dist hSne p
  set R := Metric.infDist p S
  -- `u > 0` in the ball `B(p, R)`, `z` is on its boundary, and `u z = 0`
  have hpos : ∀ y ∈ Metric.ball p R, 0 < u y := fun y hy => by
    have hyS : y ∉ S := Metric.ball_infDist_subset_compl hy
    exact not_le.1 hyS
  have hz : dist z p = R := by
    rw [dist_comm, hzR]
  have hz0 : u z = 0 := by
    refine le_antisymm hzS ?_
    have hcl : closure (Metric.ball p R) ⊆ {y | 0 ≤ u y} :=
      closure_minimal (fun y hy => (hpos y hy).le) (isClosed_le continuous_const hu.continuous)
    rw [closure_ball p hR.ne'] at hcl
    exact hcl (Metric.mem_closedBall.2 hz.le)
  -- `𝓛 u = ⟪F, ∇u⟫ + u ∇·F − ε Δu = 0`, so `ε Δu + ⟪−F, ∇u⟫ + (−∇·F) u ≤ 0` in the ball
  have hF := contDiff_correctedDrift hb ε
  have hL : ∀ y ∈ Metric.ball p R,
      ε * Δ u y + ⟪-correctedDrift b ε y, ∇ u y⟫ + -divergence (correctedDrift b ε) y * u y
        ≤ 0 := by
    intro y _
    have h := heq y
    rw [stationaryCorrectedOperator, divergence_smul ((hu.differentiable (by simp)) y)
      ((hF.differentiable (by simp)) y)] at h
    rw [inner_neg_left]
    linarith
  -- the Hopf lemma gives `⟪∇u z, z − p⟫ < 0`, but `∇u z = 0` by (a)
  have hHopf := inner_gradient_sub_neg_of_pos_on_ball hε hF.continuous.neg
    (continuous_divergence (hF.of_le (by simp))).neg (hu.of_le (by simp)) hR hL hpos hz hz0
  rw [gradient_eq_zero_of_stationaryCorrectedOperator_eq_zero hb hb_per hε hu hu_per heq hz0,
    inner_zero_left] at hHopf
  exact lt_irrefl 0 hHopf

/-- **Every normalized smooth solution of `eq:stationary-approx` is positive** (step (c) of
the assembly; "a unique normalized positive solution",
`main-ndim-projection.tex` l.235–236). For smooth periodic `b` and `ε > 0`, every normalized
smooth stationary density `u` of the corrected approximation is positive at every point: its mass
`∫_{𝕋ⁿ} u = 1` is positive, so `u` is positive at some point, and (b) applies. This is the content
of the frozen anchor `StationaryKFP.pos_of_isCorrectedStationaryDensity`, without its hypotheses
`2 ≤ n` and `∇·b = 0`. -/
theorem IsCorrectedStationaryDensity.pos {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) (x : Vec n) : 0 < u x := by
  obtain ⟨hs, hper, heq, hmass⟩ := hu
  -- `u` is positive somewhere: otherwise `∫_{𝕋ⁿ} u ≤ 0`
  obtain ⟨p, hp⟩ : ∃ p, 0 < u p := by
    by_contra h
    have hle : ∫ y, u y ∂torusVolume ≤ 0 :=
      integral_nonpos fun y => not_lt.1 fun hy => h ⟨y, hy⟩
    linarith
  exact pos_of_stationaryCorrectedOperator_eq_zero hb hb_per hε hs hper heq hp x

/-- **The normalized smooth solution of `eq:stationary-approx` is unique** (graph node
`sec:intro.stationary-densities#approx-unique`, `main-ndim-projection.tex` l.232; the uniqueness
step (d) of the assembly). For smooth periodic `b` and
`ε > 0`, two normalized smooth solutions `u₁` and `u₂`, possibly signed (ruling R2), are equal:
by (c), `u₁ > 0`, so the weighted Dirichlet identity `eq:Leps-dirichlet-identity` (l.2030–2046),
through `eq_of_isCorrectedStationaryDensity_of_pos`, gives `u₂ = u₁`. -/
theorem IsCorrectedStationaryDensity.unique {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : Vec n → ℝ}
    (h₁ : IsCorrectedStationaryDensity b ε u₁) (h₂ : IsCorrectedStationaryDensity b ε u₂) :
    u₁ = u₂ :=
  (eq_of_isCorrectedStationaryDensity_of_pos hb hb_per hε h₁ h₂ (h₁.pos hb hb_per hε)).symm

end StationaryKFP
