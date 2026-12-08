/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Approximation.IntroWeightedL2
import StationaryKFP.Approximation.IntroStructureUnconditional
import StationaryKFP.Approximation.CenteredIsometry
import StationaryKFP.Approximation.WeightedSplitting
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Torus.H1

/-!
# The limit of the stationary kinetic density

This module formalizes three steps of Proposition `prop:kinetic-limit` of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.4957–4987, proof l.4989–5046):

- `exists_weightedL2Norm_sub_localMaxwellian_mul_le_add` (graph node
  `prop:kinetic-limit#kinetic-upper`, the first line of `eq:intro-kinetic-upper`, proof
  l.4992–5000): the decomposition `ρ − M_b u₀ = (ρ − M_b u) + M_b (u − u₀)`, the centered isometry
  `‖M_b (u − u₀)‖_{L²(M_b⁻¹)} = ‖u − u₀‖_{L²}` and `‖ρ − M_b u₀‖_{L²(M_b⁻¹)} ≤ C ε + ‖u − u₀‖_{L²}`;
- `exists_torusL2Norm_marginal_sub_le_add` (graph node `prop:kinetic-limit#marginal-upper`, the
  second line of `eq:intro-kinetic-upper`, proof l.5001–5003);
- `exists_ofReal_mul_add_le_weightedL2Norm_sub_localMaxwellian_mul` (graph node
  `prop:kinetic-limit#lower-bound`, `eq:intro-kinetic-lower`, proof l.5017–5041), for non-constant
  `b`, with every inequality of the source's chain and `c'' = min{1, c'}/(2 + C_q/c')`.

The step `prop:kinetic-limit#orthogonality` (`eq:kinetic-limit-orthogonality`, l.5008–5015) is
`weightedL2Norm_sub_localMaxwellian_mul_sq` at `a = u₀`, which the lower bound uses
directly. The step `prop:kinetic-limit#convergence` (l.5004–5006) is not stated here: the
source's argument for it uses the convergence `u_ε → u₀` of Theorem
`thm:selected-stationary-limit`, and ruling R6 approves no other argument.

The route is ruling R6's "Theorem 1.4 without citing Theorem 1.3": the citations of Theorem
`thm:selected-stationary-limit` (`u₀ ∈ H¹ ⊂ L²`, l.4993–4998 and l.5009) are discharged by the
premise `MemLp u₀ 2 torusVolume`, and nothing here assumes Theorem 1.3, the convergence
`u_ε → u₀`, `𝔎_b(ε) → 0`, or any frozen anchor. Theorems 1.1 and 1.2 enter only through their
library forms `exists_weighted_L2_approximation` and `exists_projection_structure`, never through
their frozen anchors or providers. The solution `u_ε` enters only through
`IsCorrectedStationaryDensity b ε u` (inside its own proof, the library form of Theorem 1.2 takes
the existence of `u_ε` from `exists_isCorrectedStationaryDensity`, as the provider of
the frozen Theorem 1.2 does), and `ρ` only through `IsKineticStationaryDensity b ε ρ` and
`MemSM (centeredProfile b ρ)`, the explicit premise of ruling R1; nothing assumes the
Hairer–Pavliotis results or the uniqueness of `ρ`.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-- **The kinetic upper bound** (graph node `prop:kinetic-limit#kinetic-upper`, the first line of
`eq:intro-kinetic-upper`, l.4970–4974, proof l.4992–5000): for `n ≥ 2` there are `C, ε₀ > 0`,
depending only on `n` and `b`, such that for `0 < ε ≤ ε₀`, every normalized stationary kinetic
density `ρ` whose centered profile lies in `𝒮_M` (ruling R1), every normalized solution `u` of
`eq:stationary-approx` and every `u₀ ∈ L²(𝕋ⁿ)`: the decomposition
`ρ − M_b u₀ = (ρ − M_b u) + M_b (u − u₀)` (l.4994–4999), the centered isometry
`‖M_b (u − u₀)‖_{L²(M_b⁻¹)} = ‖u − u₀‖_{L²}` (`eq:centered-isometry`, l.4992–4993), and
`‖ρ − M_b u₀‖_{L²(M_b⁻¹)} ≤ C ε + ‖u − u₀‖_{L²}`. The premise `u₀ ∈ L²` discharges the citation of
Theorem `thm:selected-stationary-limit` (`u₀ ∈ H¹ ⊂ L²`); `u ∈ L²` is the smoothness of the frozen
class (`#approx-smooth`). Route: the upper bound of `exists_weighted_L2_approximation`,
`weightedL2Norm_localMaxwellian_mul` at a measurable representative of `u − u₀` (as in
`Approximation/WeightedSplitting`), and Minkowski (`eLpNorm_add_le`). -/
theorem exists_weightedL2Norm_sub_localMaxwellian_mul_le_add (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ u₀ : Vec n → ℝ, MemLp u₀ 2 torusVolume →
        (∀ p, ρ p - localMaxwellian b p * u₀ p.1 =
          (ρ p - localMaxwellian b p * u p.1) + localMaxwellian b p * (u p.1 - u₀ p.1)) ∧
        weightedL2Norm b (fun p => localMaxwellian b p * (u p.1 - u₀ p.1)) =
          torusL2Norm (fun x => u x - u₀ x) ∧
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1) ≤
          ENNReal.ofReal (C * ε) + torusL2Norm (fun x => u x - u₀ x) := by
  obtain ⟨C, ε₀, hC, hε₀, hup, -, -⟩ := exists_weighted_L2_approximation hn b hb hb_per hb_div
  refine ⟨C, ε₀, hC, hε₀, fun ε hε hεle ρ u hρ hφ hu u₀ hu₀ => ?_⟩
  have hdec : ∀ p : Vec n × Vec n, ρ p - localMaxwellian b p * u₀ p.1 =
      (ρ p - localMaxwellian b p * u p.1) + localMaxwellian b p * (u p.1 - u₀ p.1) :=
    fun p => by ring
  -- the centered isometry, at a measurable representative `a'` of `u − u₀`
  have ha : MemLp (fun x => u x - u₀ x) 2 torusVolume :=
    (memLp_torus_of_continuous hu.1.continuous).sub hu₀
  obtain ⟨a', ha'm, haa'⟩ : ∃ a' : Vec n → ℝ, Measurable a' ∧
      (fun x => u x - u₀ x) =ᵐ[torusVolume] a' :=
    ⟨ha.aestronglyMeasurable.mk _, ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      ha.aestronglyMeasurable.ae_eq_mk⟩
  have hiso : weightedL2Norm b (fun p => localMaxwellian b p * (u p.1 - u₀ p.1)) =
      torusL2Norm (fun x => u x - u₀ x) := by
    have h₁ : (fun p : Vec n × Vec n => u p.1 - u₀ p.1) =ᵐ[phaseVolume] fun p => a' p.1 := by
      rw [phaseVolume_eq_torusVolume_prod]
      exact Measure.quasiMeasurePreserving_fst.ae_eq_comp haa'
    have h₂ : (fun p => localMaxwellian b p * (u p.1 - u₀ p.1)) =ᵐ[inverseMaxwellianMeasure b]
        fun p => localMaxwellian b p * a' p.1 := by
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_eq h₁] with p hp
      rw [hp]
    change eLpNorm _ 2 (inverseMaxwellianMeasure b) = eLpNorm _ 2 torusVolume
    rw [eLpNorm_congr_ae h₂, eLpNorm_congr_ae haa']
    exact weightedL2Norm_localMaxwellian_mul hb.continuous.measurable ha'm
  refine ⟨hdec, hiso, ?_⟩
  -- Minkowski in `L²(M_b⁻¹)` and Theorem 1.1's upper bound
  have htri := eLpNorm_add_le (μ := inverseMaxwellianMeasure b) (p := 2)
    (f := fun p => ρ p - localMaxwellian b p * u p.1)
    (g := fun p => localMaxwellian b p * (u p.1 - u₀ p.1)) one_le_two
  have e : ((fun p => ρ p - localMaxwellian b p * u p.1) +
      fun p => localMaxwellian b p * (u p.1 - u₀ p.1)) =
        fun p => ρ p - localMaxwellian b p * u₀ p.1 := funext fun p => (hdec p).symm
  rw [e] at htri
  refine htri.trans ?_
  change weightedL2Norm b _ + weightedL2Norm b _ ≤ _
  rw [hiso]
  gcongr
  exact hup ε hε hεle ρ u hρ hφ hu

/-- **The marginal upper bound** (graph node `prop:kinetic-limit#marginal-upper`, the second line
of `eq:intro-kinetic-upper`, l.4975–4976, proof l.5001–5003): for `n ≥ 2` there are `C, ε₀ > 0`,
depending only on `n` and `b`, such that for `0 < ε ≤ ε₀`, every `ρ` and `u` as in the previous
target, with marginal `m`: `‖m − u‖_{L²} ≤ C ε`, and `‖m − u₀‖_{L²} ≤ C ε + ‖u − u₀‖_{L²}` for
every `u₀` (no hypothesis on `u₀` is needed: Minkowski holds for every function on this pin).
Route: part (a) of `exists_projection_structure`, `torusL2Norm_le_h1Norm`, and
`eLpNorm_add_le`. -/
theorem exists_torusL2Norm_marginal_sub_le_add (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u →
        torusL2Norm (fun x => marginal ρ x - u x) ≤ ENNReal.ofReal (C * ε) ∧
        ∀ u₀ : Vec n → ℝ, torusL2Norm (fun x => marginal ρ x - u₀ x) ≤
          ENNReal.ofReal (C * ε) + torusL2Norm (fun x => u x - u₀ x) := by
  obtain ⟨C, ε₀, hC, hε₀, ha, -⟩ := exists_projection_structure hn b hb hb_per hb_div
  refine ⟨C, ε₀, hC, hε₀, fun ε hε hεle ρ u hρ hφ hu => ?_⟩
  have hmu : torusL2Norm (fun x => marginal ρ x - u x) ≤ ENNReal.ofReal (C * ε) :=
    (torusL2Norm_le_h1Norm _ _).trans (ha ε hε hεle ρ u hρ hφ hu).2.1
  refine ⟨hmu, fun u₀ => ?_⟩
  -- Minkowski in `L²(𝕋ⁿ)`, which needs no measurability on this pin
  have htri := eLpNorm_add_le (μ := torusVolume) (p := 2) (f := fun x => marginal ρ x - u x)
    (g := fun x => u x - u₀ x) one_le_two
  have e : ((fun x => marginal ρ x - u x) + fun x => u x - u₀ x) =
      fun x => marginal ρ x - u₀ x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [e] at htri
  exact htri.trans (add_le_add_left hmu _)

/-- **The kinetic lower bound** (graph node `prop:kinetic-limit#lower-bound`,
`eq:intro-kinetic-lower`, l.4980–4986, proof l.5017–5041): for `n ≥ 2` and non-constant `b` there
are `c_b', C_q, ε₀ > 0`, depending only on `n` and `b` (the constants of parts (b) and (a) of
`thm:intro-structure`, with their common threshold), such that for `0 < ε ≤ ε₀`, every `ρ` and `u`
as in the previous targets and every `u₀ ∈ L²(𝕋ⁿ)`, with `X = ‖ρ − M_b u₀‖_{L²(M_b⁻¹)}` and
`Y = ‖u − u₀‖_{L²}`: `X ≥ ‖ρ − M_b m‖_{L²(M_b⁻¹)} ≥ c_b' ε` (l.5021–5024) and
`X ≥ ‖m − u₀‖_{L²} ≥ Y − C_q ε` (l.5026–5032), `(1 + C_q/c_b') X ≥ Y` (l.5033),
`(2 + C_q/c_b') X ≥ Y + c_b' ε ≥ min{1, c_b'} (ε + Y)` (l.5034–5039), and so
`c_b'' (ε + Y) ≤ X` with `c_b'' = min{1, c_b'}/(2 + C_q/c_b')` (l.5040–5041). No transport
corrector is needed (l.5025). Route: the splitting `eq:kinetic-limit-orthogonality` (node
`#orthogonality`, `weightedL2Norm_sub_localMaxwellian_mul_sq` at `a = u₀`), parts (a)
and (b) of `exists_projection_structure` with their common `ε₀`,
`torusL2Norm_le_h1Norm`, Minkowski, and the arithmetic of l.5033–5041 in `ℝ≥0∞`. -/
theorem exists_ofReal_mul_add_le_weightedL2Norm_sub_localMaxwellian_mul (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) (hb_nc : ¬ ∃ b₀, ∀ x, b x = b₀) :
    ∃ c Cq ε₀ : ℝ, 0 < c ∧ 0 < Cq ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ u₀ : Vec n → ℝ, MemLp u₀ 2 torusVolume →
        (ENNReal.ofReal (c * ε) ≤
            weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ∧
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ≤
            weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1)) ∧
        (torusL2Norm (fun x => u x - u₀ x) ≤
            torusL2Norm (fun x => marginal ρ x - u₀ x) + ENNReal.ofReal (Cq * ε) ∧
          torusL2Norm (fun x => marginal ρ x - u₀ x) ≤
            weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1)) ∧
        torusL2Norm (fun x => u x - u₀ x) ≤ ENNReal.ofReal (1 + Cq / c) *
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1) ∧
        (ENNReal.ofReal (min 1 c) * (ENNReal.ofReal ε + torusL2Norm (fun x => u x - u₀ x)) ≤
            torusL2Norm (fun x => u x - u₀ x) + ENNReal.ofReal (c * ε) ∧
          torusL2Norm (fun x => u x - u₀ x) + ENNReal.ofReal (c * ε) ≤
            ENNReal.ofReal (2 + Cq / c) *
              weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1)) ∧
        ENNReal.ofReal (min 1 c / (2 + Cq / c)) *
            (ENNReal.ofReal ε + torusL2Norm (fun x => u x - u₀ x)) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1) := by
  obtain ⟨Cq, ε₀, hCq, hε₀, ha, hlb⟩ := exists_projection_structure hn b hb hb_per hb_div
  obtain ⟨c, hc, hlow⟩ := hlb hb_nc
  refine ⟨c, Cq, ε₀, hc, hCq, hε₀, fun ε hε hεle ρ u hρ hφ hu u₀ hu₀ => ?_⟩
  -- the splitting at `a = u₀` (node `#orthogonality`): `X` dominates both of its terms
  have hsplit := weightedL2Norm_sub_localMaxwellian_mul_sq hb hρ hφ hu₀
  set X := weightedL2Norm b (fun p => ρ p - localMaxwellian b p * u₀ p.1)
  set Y := torusL2Norm (fun x => u x - u₀ x)
  have hX₁ : weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ≤ X := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [hsplit]
    exact le_add_self
  have hX₂ : torusL2Norm (fun x => marginal ρ x - u₀ x) ≤ X := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [hsplit]
    exact le_self_add
  -- part (b): `X ≥ ‖ρ − M_b m‖ ≥ c ε`; part (a) and Minkowski: `Y ≤ ‖m − u₀‖ + C_q ε`
  have hB := hlow ε hε hεle ρ hρ hφ
  have hmu : torusL2Norm (fun x => marginal ρ x - u x) ≤ ENNReal.ofReal (Cq * ε) :=
    (torusL2Norm_le_h1Norm _ _).trans (ha ε hε hεle ρ u hρ hφ hu).2.1
  have hY₀ : Y ≤ torusL2Norm (fun x => marginal ρ x - u₀ x) + ENNReal.ofReal (Cq * ε) := by
    have htri := eLpNorm_add_le (μ := torusVolume) (p := 2) (f := fun x => marginal ρ x - u₀ x)
      (g := fun x => u x - marginal ρ x) one_le_two
    have e : ((fun x => marginal ρ x - u₀ x) + fun x => u x - marginal ρ x) =
        fun x => u x - u₀ x := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [e] at htri
    refine htri.trans (add_le_add le_rfl ?_)
    have hc := eLpNorm_sub_comm (fun x => u x) (fun x => marginal ρ x) 2 torusVolume
    change eLpNorm (fun x => u x - marginal ρ x) 2 torusVolume ≤ _
    exact (le_of_eq hc).trans hmu
  -- the arithmetic of l.5033–5041, in `ℝ≥0∞`
  have hq : 0 ≤ Cq / c := div_nonneg hCq.le hc.le
  have hCqX : ENNReal.ofReal (Cq * ε) ≤ ENNReal.ofReal (Cq / c) * X := by
    calc ENNReal.ofReal (Cq * ε) = ENNReal.ofReal (Cq / c) * ENNReal.ofReal (c * ε) := by
          rw [← ENNReal.ofReal_mul hq]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (Cq / c) * X := by
          gcongr
          exact hB.trans hX₁
  have h1 : Y ≤ ENNReal.ofReal (1 + Cq / c) * X := by
    rw [ENNReal.ofReal_add zero_le_one hq, ENNReal.ofReal_one, add_mul, one_mul]
    exact hY₀.trans (add_le_add hX₂ hCqX)
  have h2 : ENNReal.ofReal (min 1 c) * (ENNReal.ofReal ε + Y) ≤ Y + ENNReal.ofReal (c * ε) := by
    rw [mul_add, add_comm]
    gcongr
    · calc ENNReal.ofReal (min 1 c) * Y ≤ 1 * Y := by
            gcongr
            exact ENNReal.ofReal_le_one.2 (min_le_left _ _)
        _ = Y := one_mul Y
    · rw [← ENNReal.ofReal_mul (le_min zero_le_one hc.le)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le)
  have h3 : Y + ENNReal.ofReal (c * ε) ≤ ENNReal.ofReal (2 + Cq / c) * X := by
    rw [show (2 : ℝ) + Cq / c = 1 + (1 + Cq / c) by ring,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul,
      add_comm X]
    exact add_le_add h1 (hB.trans hX₁)
  refine ⟨⟨hB, hX₁⟩, ⟨hY₀, hX₂⟩, h1, ⟨h2, h3⟩, ?_⟩
  -- `c'' = min{1, c}/(2 + C_q/c)`
  have hD : 0 < 2 + Cq / c := by positivity
  calc ENNReal.ofReal (min 1 c / (2 + Cq / c)) * (ENNReal.ofReal ε + Y)
      = ENNReal.ofReal (2 + Cq / c)⁻¹ * (ENNReal.ofReal (min 1 c) * (ENNReal.ofReal ε + Y)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hD.le), inv_mul_eq_div]
    _ ≤ ENNReal.ofReal (2 + Cq / c)⁻¹ * (ENNReal.ofReal (2 + Cq / c) * X) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) zero_le
    _ = X := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hD.le), inv_mul_cancel₀ hD.ne',
          ENNReal.ofReal_one, one_mul]

end StationaryKFP
