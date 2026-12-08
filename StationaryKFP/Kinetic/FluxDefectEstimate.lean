/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import Mathlib.Analysis.InnerProductSpace.Calculus
import StationaryKFP.Kinetic.FluxDefectBound
import StationaryKFP.Kinetic.FluxDefectMoment
import StationaryKFP.Kinetic.MacroBounds
import StationaryKFP.Kinetic.MacroMicroBounds
import StationaryKFP.Kinetic.MicroscopicXRegularity
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Kinetic.VelocityPolynomialSM
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.L2NormIntegral

/-!
# The flux-defect estimate

Step 3 ("Using microscopic `x`-regularity") of the proof of
`lem:stationary-flux-defect-estimate` in `main-ndim-projection.tex` (commit `1f1676f`; graph nodes
`lem:stationary-flux-defect-estimate#xr-by-flux`, l.2926–2946, and
`lem:stationary-flux-defect-estimate#absorption`, l.2947–2969), the lemma itself (graph node
`lem:stationary-flux-defect-estimate`, l.2811–2837, proof l.2839–2970), and one infrastructure
lemma. Let `b` be a smooth, `ℤⁿ`-periodic, incompressible flow and let `h, R ∈ 𝒮_M` satisfy
`eq:stationary-pair-hypotheses` (l.2101–2108). With `q = Π h`, `r = (I − Π) h`, the flux defect
`𝒟_ε` of `eq:flux-defect` (l.2117–2125) and `𝓜_R = ‖∫ y R M dy‖_{L²}` (l.2815–2822):

* `MemSM.continuous_integral_mul_maxwellian_smul` (infrastructure, no graph node): for
  `f ∈ 𝒮_M`, the first velocity moment `x ↦ ∫ y f(x, y) M(y) dy` is continuous;
* `exists_xr_by_flux_source` (`#xr-by-flux`, `eq:xr-by-flux-source`): Pythagoras
  `‖h‖²_𝓗 = ‖q‖²_{L²} + ‖r‖²_𝓗` (l.2927–2930), and
  `‖∇ₓr‖_𝓗 ≤ C_b ε^{−1/2} ‖𝒟_ε‖_{L²} + C_b ε^{5/2} ‖R‖_𝓗 + C_b ε² ‖∇ₓR‖_𝓗` (l.2931–2946);
* `exists_stationary_flux_defect_absorption` (`#absorption`): with `C_b ε_b^{1/2} ≤ 1/2`, the
  substituted bound
  `‖𝒟_ε‖_{L²} ≤ C_b ε^{1/2} ‖𝒟_ε‖_{L²} + C_b ε ‖r‖_𝓗 + C_b ε^{7/2} ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗
  + C_b ε² 𝓜_R` (l.2947–2966) and the absorbed bound with the constant `2 C_b` (l.2967–2969);
* `exists_stationary_flux_defect_estimate` (the lemma, `eq:stationary-flux-defect-estimate`):
  `‖𝒟_ε‖_{L²} ≤ C_b ε ‖r‖_𝓗 + C_b ε^{7/2} ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R`.

The norms are real integrals over `gaussianPhaseMeasure = M(y) dx dy` and `torusVolume`:
`‖r‖²_𝓗 = ∫ r²`, `‖∇ₓr‖²_𝓗 = Σₖ ∫ (∂ₖr)²` with `∂ₖ = positionPartial k`, `‖R‖²_𝓗 = ∫ R²`,
`‖∇ₓR‖²_𝓗 = Σₖ ∫ (∂ₖR)²`, `‖𝒟_ε‖²_{L²} = ∫ |𝒟_ε|²` and `𝓜_R² = ∫ |∫ (R M) y dy|²`. Half powers
are `Real.sqrt ε` times integer powers: `ε^{−1/2} = 1/√ε`, `ε^{5/2} = ε² √ε`, `ε^{7/2} = ε³ √ε`.

**Route.** The moment is smooth, so continuous: its coordinates are `Π(yᵢ f)`
(`integral_mul_maxwellian_smul_apply`, with `integrable_coord_mul_fiber`), and `yᵢ f ∈ 𝒮_M`
(`MemSM.coord_mul`) has a smooth projection (`MemSM.contDiff_maxwellianProjection`), as in
`MemSM.contDiff_fluxDefect`. For `#xr-by-flux`, Pythagoras
(`integral_sq_eq_integral_maxwellianProjection_sq_add`) splits `‖h‖²_𝓗` in the
`x`-regularity lemma `eq:microscopic-x-regularity`
(`sum_integral_positionPartial_sub_maxwellianProjection_sq_le`, graph node
`lem:smooth-microscopic-x-regularity`),
`‖∇ₓr‖²_𝓗 ≤ C ε (‖∇ₓq‖²_{L²} + ‖∇_y r‖²_𝓗 + ‖h‖²_𝓗) + C ε⁴ ‖∇ₓR‖²_𝓗`; the squared
macroscopic bound (D') (`exists_sq_mul_integral_maxwellianProjection_sq_add_le`) bounds
`ε² (‖q‖²_{L²} + ‖∇ₓq‖²_{L²})` by `C ‖𝒟_ε‖²_{L²}`, and `eq:basic-micro-by-flux`
(`exists_basic_micro_by_flux`, graph node `lem:basic-stationary-macro-micro#micro-closure`)
bounds `‖∇_y r‖²_𝓗 + ‖r‖²_𝓗` by `2 C² (‖𝒟_ε‖²_{L²} + ε⁴ ‖R‖²_𝓗)`. With `ε ≤ ε⁻¹` (from
`ε ≤ 1`) this gives `‖∇ₓr‖²_𝓗 ≤ K (ε⁻¹ ‖𝒟_ε‖²_{L²} + ε⁵ ‖R‖²_𝓗 + ε⁴ ‖∇ₓR‖²_𝓗)`, and
`√(a + b + c) ≤ √a + √b + √c`. For `#absorption`, `eq:flux-defect-before-xr`
(`torusL2Norm_fluxDefect_le`, graph node `lem:stationary-flux-defect-estimate#transport-term`),
`‖𝒟_ε‖_{L²} ≤ C ε (‖∇ₓr‖_𝓗 + ‖r‖_𝓗) + ε² 𝓜_R` in `ℝ≥0∞`, becomes a real inequality through
`torusL2Norm_eq_ofReal_sqrt_integral` for the continuous `𝒟_ε` (`MemSM.contDiff_fluxDefect`) and
the continuous moment; `#xr-by-flux` and `ε ε^{−1/2} = ε^{1/2}` give the substituted bound, and
`C ε^{1/2} ≤ C ε_b^{1/2} ≤ 1/2` absorbs its first term. The absorption needs
`‖𝒟_ε‖_{L²} < ∞`, which holds because `h ∈ 𝒮_M`; here `‖𝒟_ε‖_{L²}` is a real number.

**The weight premise.** Every target but the infrastructure lemma carries the premise
`∀ u, IsCorrectedStationaryDensity b ε u → …`, right after `∀ ε, 0 < ε → ε ≤ ε_b →`, inherited
from `Kinetic/MacroBounds`: the proof of `lem:resolvent` (i) divides by the normalized smooth
solution `u_ε` of `eq:stationary-approx` at the same `ε` (l.2012–2016). The premise is
discharged by the roots' own hypotheses (Theorems 1.1 and 1.2 (a) quantify over `u`) or
by the existence of `u_ε`. The solution enters only as this weight, inside those bounds: its
smoothness and periodicity are part of the frozen solution class `IsCorrectedStationaryDensity`
(`Defs`), and its positivity is the proved `IsCorrectedStationaryDensity.pos`. Nothing here
assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the
existence or uniqueness of the solution.

**Ranges and constants.** Every constant is chosen before `ε`, `u`, `h` and `R`, and depends only
on `n` and `b` (l.641–643). The `ε_b` of `#xr-by-flux` is the minimum of those of
`eq:basic-micro-by-flux` (at most `1`) and of the `x`-regularity lemma; `#absorption` decreases
it to `min ε_b (2 C_b)⁻²`, so that `C_b ε_b^{1/2} ≤ 1/2`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-! ## The first velocity moment -/

/-- **The first velocity moment of an `𝒮_M` function is continuous** (infrastructure, no graph
node): for `f ∈ 𝒮_M`, `x ↦ ∫ y f(x, y) M(y) dy` is continuous. With
`torusL2Norm_eq_ofReal_sqrt_integral` it turns the moment term `ε² 𝓜_R` of
`torusL2Norm_fluxDefect_le` (l.2911–2924) into the real form of `𝓜_R` (l.2815–2822). -/
theorem MemSM.continuous_integral_mul_maxwellian_smul {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    Continuous fun x => ∫ y, (f (x, y) * maxwellian y) • y := by
  have hmom : ContDiff ℝ ∞ fun x => ∫ y, (f (x, y) * maxwellian y) • y := by
    rw [contDiff_euclidean]
    intro i
    have e : (fun x => (∫ y, (f (x, y) * maxwellian y) • y) i) =
        maxwellianProjection (fun p => p.2 i * f p) := by
      funext x
      rw [integral_mul_maxwellian_smul_apply (φ := fun y => f (x, y))
        (fun j => integrable_coord_mul_fiber hf j x) i]
      rfl
    rw [e]
    exact (hf.coord_mul i).contDiff_maxwellianProjection
  exact hmom.continuous

/-! ## Real inequalities -/

/-- `√X ≤ a + b + c` from `X ≤ a² + b² + c²`, for `a, b, c ≥ 0`. -/
private theorem sqrt_le_add_add_of_le_sq_add_sq_add_sq {X a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : X ≤ a ^ 2 + b ^ 2 + c ^ 2) : Real.sqrt X ≤ a + b + c := by
  rw [Real.sqrt_le_left (by positivity)]
  have e : (a + b + c) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + b * c + a * c) := by ring
  have : 0 ≤ a * b + b * c + a * c := by positivity
  linarith

/-- The arithmetic of `eq:xr-by-flux-source` (l.2931–2946), with `X = ‖∇ₓr‖²_𝓗`,
`Q = ‖q‖²_{L²}`, `Q' = ‖∇ₓq‖²_{L²}`, `G = ‖∇_y r‖²_𝓗`, `S = ‖r‖²_𝓗`, `H = ‖h‖²_𝓗`,
`F = ‖𝒟_ε‖²_{L²}`, `P = ‖R‖²_𝓗` and `P' = ‖∇ₓR‖²_𝓗`: `eq:microscopic-x-regularity`,
Pythagoras, (D') and `eq:basic-micro-by-flux` give `ε X ≤ K (F + ε⁶ P + ε⁵ P')`, with
`K = C₈ (C_D + 2 C₂² + 1)`, and the constant of the conclusion is `√K + 1`. -/
private theorem xr_arith {ε C₈ CD C₂ X Q Q' G S H F P P' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hC₈ : 0 ≤ C₈) (hCD : 0 ≤ CD) (hG : 0 ≤ G) (hS : 0 ≤ S) (hF : 0 ≤ F) (hP : 0 ≤ P)
    (hP' : 0 ≤ P') (hX : X ≤ C₈ * ε * (Q' + G + H) + C₈ * ε ^ 4 * P') (hH : H = Q + S)
    (hD : ε ^ 2 * (Q + Q') ≤ CD * F)
    (hM : Real.sqrt G + Real.sqrt S ≤ C₂ * Real.sqrt F + C₂ * ε ^ 2 * Real.sqrt P) :
    Real.sqrt X ≤
      (Real.sqrt (C₈ * (CD + 2 * C₂ ^ 2 + 1)) + 1) / Real.sqrt ε * Real.sqrt F
        + (Real.sqrt (C₈ * (CD + 2 * C₂ ^ 2 + 1)) + 1) * ε ^ 2 * Real.sqrt ε * Real.sqrt P
        + (Real.sqrt (C₈ * (CD + 2 * C₂ ^ 2 + 1)) + 1) * ε ^ 2 * Real.sqrt P' := by
  -- `‖∇_y r‖²_𝓗 + ‖r‖²_𝓗 ≤ 2 C₂² F + 2 C₂² ε⁴ P`, from `eq:basic-micro-by-flux`.
  have hGS : G + S ≤ 2 * C₂ ^ 2 * F + 2 * C₂ ^ 2 * ε ^ 4 * P := by
    have h1 : (Real.sqrt G + Real.sqrt S) ^ 2 ≤
        (C₂ * Real.sqrt F + C₂ * ε ^ 2 * Real.sqrt P) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM 2
    have e1 : (Real.sqrt G + Real.sqrt S) ^ 2 =
        Real.sqrt G ^ 2 + Real.sqrt S ^ 2 + 2 * (Real.sqrt G * Real.sqrt S) := by ring
    have e2 : (C₂ * Real.sqrt F + C₂ * ε ^ 2 * Real.sqrt P) ^ 2 =
        C₂ ^ 2 * Real.sqrt F ^ 2 + C₂ ^ 2 * ε ^ 4 * Real.sqrt P ^ 2
          + 2 * (C₂ * Real.sqrt F) * (C₂ * ε ^ 2 * Real.sqrt P) := by ring
    have e3 : (C₂ * Real.sqrt F - C₂ * ε ^ 2 * Real.sqrt P) ^ 2 =
        C₂ ^ 2 * Real.sqrt F ^ 2 + C₂ ^ 2 * ε ^ 4 * Real.sqrt P ^ 2
          - 2 * (C₂ * Real.sqrt F) * (C₂ * ε ^ 2 * Real.sqrt P) := by ring
    have h2 : 0 ≤ (C₂ * Real.sqrt F - C₂ * ε ^ 2 * Real.sqrt P) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ Real.sqrt G * Real.sqrt S := by positivity
    rw [Real.sq_sqrt hG, Real.sq_sqrt hS] at e1
    rw [Real.sq_sqrt hF, Real.sq_sqrt hP] at e2 e3
    linarith
  -- `ε X ≤ K (F + ε⁶ P + ε⁵ P')`.
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hεX : ε * X ≤ C₈ * (ε ^ 2 * (Q' + G + H)) + C₈ * (ε ^ 5 * P') := by
    have := mul_le_mul_of_nonneg_left hX hε.le
    linarith
  have hsum : ε ^ 2 * (Q' + G + H) ≤ CD * F + 2 * C₂ ^ 2 * F + 2 * C₂ ^ 2 * ε ^ 6 * P := by
    have h1 := mul_le_mul_of_nonneg_left hGS (sq_nonneg ε)
    have h2 : ε ^ 2 * (2 * C₂ ^ 2 * F) ≤ 2 * C₂ ^ 2 * F :=
      mul_le_of_le_one_left (by positivity) hε2
    have hH' : ε ^ 2 * H = ε ^ 2 * Q + ε ^ 2 * S := by rw [hH]; ring
    linarith
  set K := C₈ * (CD + 2 * C₂ ^ 2 + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hεK : ε * X ≤ K * (F + ε ^ 6 * P + ε ^ 5 * P') := by
    have h1 := mul_le_mul_of_nonneg_left hsum hC₈
    have k1 : 0 ≤ C₈ * F := by positivity
    have k2 : 0 ≤ C₈ * CD * (ε ^ 6 * P) := by positivity
    have k3 : 0 ≤ C₈ * (ε ^ 6 * P) := by positivity
    have k4 : 0 ≤ C₈ * CD * (ε ^ 5 * P') := by positivity
    have k5 : 0 ≤ C₈ * C₂ ^ 2 * (ε ^ 5 * P') := by positivity
    linarith
  -- The square roots.
  set L := Real.sqrt K + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  have hKL : K ≤ L ^ 2 := by
    have e : L ^ 2 = Real.sqrt K ^ 2 + 2 * Real.sqrt K + 1 := by rw [hL]; ring
    rw [Real.sq_sqrt hK0] at e
    have : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    linarith
  have hsε := Real.sq_sqrt hε.le
  have hsε0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  refine sqrt_le_add_add_of_le_sq_add_sq_add_sq (by positivity) (by positivity) (by positivity) ?_
  have ea : ε * (L / Real.sqrt ε * Real.sqrt F) ^ 2 = L ^ 2 * F := by
    rw [show (L / Real.sqrt ε * Real.sqrt F) ^ 2 = L ^ 2 / Real.sqrt ε ^ 2 * Real.sqrt F ^ 2 by
      ring, hsε, Real.sq_sqrt hF]
    field_simp
  have eb : ε * (L * ε ^ 2 * Real.sqrt ε * Real.sqrt P) ^ 2 = L ^ 2 * (ε ^ 6 * P) := by
    rw [show (L * ε ^ 2 * Real.sqrt ε * Real.sqrt P) ^ 2 =
      L ^ 2 * ε ^ 4 * Real.sqrt ε ^ 2 * Real.sqrt P ^ 2 by ring, hsε, Real.sq_sqrt hP]
    ring
  have ec : ε * (L * ε ^ 2 * Real.sqrt P') ^ 2 = L ^ 2 * (ε ^ 5 * P') := by
    rw [show (L * ε ^ 2 * Real.sqrt P') ^ 2 = L ^ 2 * ε ^ 4 * Real.sqrt P' ^ 2 by ring,
      Real.sq_sqrt hP']
    ring
  have hfin : ε * X ≤ ε * ((L / Real.sqrt ε * Real.sqrt F) ^ 2
      + (L * ε ^ 2 * Real.sqrt ε * Real.sqrt P) ^ 2 + (L * ε ^ 2 * Real.sqrt P') ^ 2) := by
    rw [mul_add, mul_add, ea, eb, ec]
    have := mul_le_mul_of_nonneg_right hKL (by positivity : 0 ≤ F + ε ^ 6 * P + ε ^ 5 * P')
    linarith
  exact le_of_mul_le_mul_left hfin hε

/-- The arithmetic of `#absorption` (l.2947–2966): `eq:flux-defect-before-xr`
`a ≤ C₅ ε (x + s) + ε² m` and `eq:xr-by-flux-source` `x ≤ Cₓ t⁻¹ a + Cₓ ε² t p + Cₓ ε² p'`, with
`t = √ε`, give the substituted bound, for every `C ≥ C₅ Cₓ, C₅, 1`. -/
private theorem absorption_arith {ε t C₅ Cx C a x s p p' m : ℝ} (ht0 : 0 < t) (ht : t ^ 2 = ε)
    (hC₅ : 0 ≤ C₅) (h1 : C₅ * Cx ≤ C) (h2 : C₅ ≤ C) (h3 : 1 ≤ C) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hm : 0 ≤ m) (h5 : a ≤ C₅ * ε * (x + s) + ε ^ 2 * m)
    (hx : x ≤ Cx / t * a + Cx * ε ^ 2 * t * p + Cx * ε ^ 2 * p') :
    a ≤ C * t * a + C * ε * s + C * ε ^ 3 * t * p + C * ε ^ 3 * p' + C * ε ^ 2 * m := by
  have hε : 0 < ε := by rw [← ht]; positivity
  have hεt : ε * (Cx / t * a) = Cx * t * a := by
    rw [← ht]
    field_simp
  have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C₅ * ε)
  have e1 : C₅ * ε * (Cx / t * a) = C₅ * Cx * t * a := by
    rw [mul_assoc, hεt]
    ring
  have k1 : C₅ * Cx * (t * a) ≤ C * (t * a) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have k2 : C₅ * Cx * (ε ^ 3 * t * p) ≤ C * (ε ^ 3 * t * p) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have k3 : C₅ * Cx * (ε ^ 3 * p') ≤ C * (ε ^ 3 * p') :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have k4 : C₅ * (ε * s) ≤ C * (ε * s) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have k5 : 1 * (ε ^ 2 * m) ≤ C * (ε ^ 2 * m) := mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

/-! ## `∇ₓr` through the flux defect -/

/-- **`∇ₓr` controlled by the flux defect and the source `eq:xr-by-flux-source`** (graph node
`lem:stationary-flux-defect-estimate#xr-by-flux`; Step 3 of the proof of
`lem:stationary-flux-defect-estimate`, l.2926–2946): for `n ≥ 2` there are `C_b > 0` and
`ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized
smooth solution `u` of `eq:stationary-approx` (the weight premise) and all `h, R ∈ 𝒮_M`
satisfying `eq:stationary-pair-hypotheses`, with `q = Π h` and `r = (I − Π) h`:
`‖h‖²_𝓗 = ‖q‖²_{L²} + ‖r‖²_𝓗` (l.2927–2930), and
`‖∇ₓr‖_𝓗 ≤ C_b ε^{−1/2} ‖𝒟_ε‖_{L²} + C_b ε^{5/2} ‖R‖_𝓗 + C_b ε² ‖∇ₓR‖_𝓗` (l.2931–2946), from
`lem:smooth-microscopic-x-regularity` and `lem:basic-stationary-macro-micro`. -/
theorem exists_xr_by_flux_source (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        ∫ p, h p ^ 2 ∂gaussianPhaseMeasure =
            ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + ∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure ∧
          Real.sqrt (∑ k, ∫ p, positionPartial k
              (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2 ∂gaussianPhaseMeasure) ≤
            C / Real.sqrt ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
              + C * ε ^ 2 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure) := by
  obtain ⟨C₂, ε₂, -, hε₂, hε₂1, hM⟩ := exists_basic_micro_by_flux hn hb hb_per hb_div
  obtain ⟨CD, hCD, hD⟩ := exists_sq_mul_integral_maxwellianProjection_sq_add_le hn hb hb_per hb_div
  obtain ⟨C₈, hC₈, ε₈, hε₈, hX⟩ :=
    sum_integral_positionPartial_sub_maxwellianProjection_sq_le hb hb_per
  refine ⟨Real.sqrt (C₈ * (CD + 2 * C₂ ^ 2 + 1)) + 1, min ε₂ ε₈, by positivity,
    lt_min hε₂ hε₈, (min_le_left _ _).trans hε₂1,
    fun ε hε hεle u hu h R hh hR heq hmass hR0 => ?_⟩
  have hεle₂ : ε ≤ ε₂ := hεle.trans (min_le_left _ _)
  -- Pythagoras (l.2927–2930).
  have hpyth := integral_sq_eq_integral_maxwellianProjection_sq_add hh.memLp
    (memLp_torus_of_continuous hh.contDiff_maxwellianProjection.continuous)
  refine ⟨hpyth, ?_⟩
  exact xr_arith hε (hεle₂.trans hε₂1) hC₈ hCD.le (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (hX ε hε (hεle.trans (min_le_right _ _)) h R hh hR heq hR0) hpyth
    (hD ε hε u hu h R hh heq hmass hR0) (hM ε hε hεle₂ u hu h R hh hR heq hmass hR0)

/-! ## The absorption and the lemma -/

/-- **The `ε_b` choice closing the flux-defect loop** (graph node
`lem:stationary-flux-defect-estimate#absorption`; l.2947–2969): for `n ≥ 2` there are `C_b > 0`
and `ε_b ∈ (0, 1]` with `C_b ε_b^{1/2} ≤ 1/2`, depending only on `n` and `b`, such that for
`0 < ε ≤ ε_b`, every normalized smooth solution `u` of `eq:stationary-approx` (the weight premise)
and all `h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses`: substituting
`eq:xr-by-flux-source` into `eq:flux-defect-before-xr` gives `‖𝒟_ε‖_{L²} ≤ C_b ε^{1/2}
‖𝒟_ε‖_{L²} + C_b ε ‖r‖_𝓗 + C_b ε^{7/2} ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R` (l.2947–2966), and
absorbing the first term gives `eq:stationary-flux-defect-estimate` with the constant `2 C_b`
(l.2967–2969). Here `𝓜_R = ‖∫ y R M dy‖_{L²}` (l.2815–2822). -/
theorem exists_stationary_flux_defect_absorption (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ C * Real.sqrt εb ≤ 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            C * Real.sqrt ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
              + C * ε * Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume) ∧
          Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
            2 * (C * ε * Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
              + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2
                  ∂gaussianPhaseMeasure)
              + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                  ∂torusVolume)) := by
  obtain ⟨C₅, hC₅, h5⟩ := torusL2Norm_fluxDefect_le hb hb_per hb_div
  obtain ⟨Cx, εx, hCx, hεx, hεx1, hx⟩ := exists_xr_by_flux_source hn hb hb_per hb_div
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C₅ * Cx + C₅ + 1 := ⟨_, rfl⟩
  have hC5x : 0 ≤ C₅ * Cx := mul_nonneg hC₅ hCx.le
  have hC1 : C₅ * Cx ≤ C := by rw [hCdef]; linarith
  have hC2 : C₅ ≤ C := by rw [hCdef]; linarith
  have hC3 : 1 ≤ C := by rw [hCdef]; linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨εb, hεbdef⟩ : ∃ εb : ℝ, εb = min εx ((2 * C)⁻¹ ^ 2) := ⟨_, rfl⟩
  have hCεb : C * Real.sqrt εb ≤ 1 / 2 := by
    calc C * Real.sqrt εb ≤ C * Real.sqrt ((2 * C)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hεbdef ▸ min_le_right _ _)) hC0.le
      _ = C * (2 * C)⁻¹ := by rw [Real.sqrt_sq (by positivity)]
      _ = 1 / 2 := by field_simp
  refine ⟨C, εb, hC0, hεbdef ▸ lt_min hεx (by positivity), hεbdef ▸ (min_le_left _ _).trans hεx1,
    hCεb, fun ε hε hεle u hu h R hh hR heq hmass hR0 => ?_⟩
  have hεx' : ε ≤ εx := hεle.trans (hεbdef ▸ min_le_left _ _)
  -- The bound `eq:flux-defect-before-xr`, in real form.
  have hb5 : Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
      C₅ * ε * (Real.sqrt (∑ k, ∫ p, positionPartial k
            (fun p' => h p' - maxwellianProjection h p'.1) p ^ 2 ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure))
        + ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2 ∂torusVolume) := by
    have key := h5 ε hε h R hh heq
    rw [torusL2Norm_eq_ofReal_sqrt_integral (hh.contDiff_fluxDefect hb ε).continuous,
      torusL2Norm_eq_ofReal_sqrt_integral (MemSM.continuous_integral_mul_maxwellian_smul hR),
      ← ENNReal.ofReal_mul (sq_nonneg ε),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₅ hε.le)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (sq_nonneg ε) (Real.sqrt_nonneg _))] at key
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key
  have h1 := absorption_arith (Real.sqrt_pos.2 hε) (Real.sq_sqrt hε.le) hC₅ hC1 hC2 hC3
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hb5 (hx ε hε hεx' u hu h R hh hR heq hmass hR0).2
  refine ⟨h1, ?_⟩
  -- The absorption (l.2967–2969): `C √ε ≤ C √ε_b ≤ 1/2`.
  have hCt : C * Real.sqrt ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hεle) hC0.le).trans hCεb
  have := mul_le_mul_of_nonneg_right hCt
    (Real.sqrt_nonneg (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume))
  linarith

/-- **The flux defect bounded by the microscopic part and the source
`eq:stationary-flux-defect-estimate`** (graph node `lem:stationary-flux-defect-estimate`,
l.2811–2837, proof l.2839–2970): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending
only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized smooth solution `u` of
`eq:stationary-approx` (the weight premise) and all `h, R ∈ 𝒮_M` satisfying
`eq:stationary-pair-hypotheses`, with `r = (I − Π) h`, the flux defect `𝒟_ε` and
`𝓜_R = ‖∫ y R M dy‖_{L²}`,
`‖𝒟_ε‖_{L²} ≤ C_b ε ‖r‖_𝓗 + C_b ε^{7/2} ‖R‖_𝓗 + C_b ε³ ‖∇ₓR‖_𝓗 + C_b ε² 𝓜_R`. -/
theorem exists_stationary_flux_defect_estimate (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ≤
          C * ε * Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 3 * Real.sqrt ε * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 3 * Real.sqrt (∑ k, ∫ p, positionPartial k R p ^ 2 ∂gaussianPhaseMeasure)
            + C * ε ^ 2 * Real.sqrt (∫ x, ‖∫ y, (R (x, y) * maxwellian y) • y‖ ^ 2
                ∂torusVolume) := by
  obtain ⟨C, εb, hC, hεb, hεb1, -, hA⟩ :=
    exists_stationary_flux_defect_absorption hn hb hb_per hb_div
  refine ⟨2 * C, εb, by positivity, hεb, hεb1,
    fun ε hε hεle u hu h R hh hR heq hmass hR0 => ?_⟩
  exact (hA ε hε hεle u hu h R hh hR heq hmass hR0).2.trans_eq (by ring)

end StationaryKFP
