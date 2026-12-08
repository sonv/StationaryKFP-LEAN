/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Approximation.CenteredEquation
import StationaryKFP.Approximation.ErrorMass
import StationaryKFP.Approximation.ProfileEquation
import StationaryKFP.Approximation.ResidualMoments
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The error equation and the first-order profile

This module formalizes the graph node `prop:stationary-profile` of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.1538–1559, proof l.1561–1585) for the
first-order profile `f = u + ε g[u]` (`firstOrderProfile`, l.1383–1386) of a normalized smooth
solution `u` of `eq:stationary-approx`, the exact residual `R = G u + 𝒯 g[u]`
(`stationaryResidual`, l.1532–1536) and the error `h = φ − f` (l.1548–1551), where
`φ(x, y) = ρ(x, b(x) + y) / M(y)` is the centered profile (`centeredProfile`, `eq:approx-1`,
l.1076–1081) of a normalized stationary kinetic density `ρ` with the same `b` and `ε`:

- `transportOperator_sub_ornsteinUhlenbeck_centeredProfile_sub_firstOrderProfile`: the error
  equation `𝒯h − ε⁻¹ L h = −ε R`, the first identity of `eq:stationary-error-equation`
  (l.1552–1558). The proof is the source's (l.1581–1582): subtract the profile equation
  `(𝒯 − ε⁻¹ L) f = ε R` (`IsCorrectedStationaryDensity.transportOperator_firstOrderProfile_sub`,
  graph node `prop:stationary-profile#profile-equation`) from `eq:phi` (l.1160–1164),
  `(𝒯 − ε⁻¹ L) φ = 0` (`transportOperator_sub_ornsteinUhlenbeck_centeredProfile`).
  This uses that `𝒯` and `L` are linear: `𝒯` on `C¹` functions, by its expanded form
  `eq:T-decomposition` (`transportOperator_eq_decomposition`), which is linear in the function,
  and `L = Δ_y − y·∇_y` on functions with `C²` velocity fibers. Both profiles are smooth: `φ`
  because `ρ`, `b` and `M` are smooth and `M > 0`, and `f` because the corrector `g[u]` is built
  from `u`, `∇ₓ u`, `c = (D_x b) b` and the strain rate `S` by sums and products with polynomials
  in `y`. The smoothness lemmas for `φ` and for `g[u]` are private copies of those of
  `StationaryKFP.Approximation.CenteredEquation` and
  `StationaryKFP.Approximation.ResidualGradientBound`; the error equation does not assume `b`
  periodic, so the smoothness of `f` is not taken from `memSM_firstOrderProfile`.
- `stationary_profile_identities`: the node, the conjunction of its six identities, each a proved
  theorem. `Π f = u` and the flux `eq:Q-flux` with `a = u` (`maxwellianProjection_firstOrderProfile`
  and `integral_maxwellian_mul_firstOrderProfile_smul`, graph node
  `prop:stationary-profile#mass-flux`); the profile equation (graph node
  `prop:stationary-profile#profile-equation`); `Π R = 0`
  (`maxwellianProjection_stationaryResidual`, graph node
  `prop:stationary-profile#residual-mean-zero`); the error equation above; and
  `∫∫ h M dx dy = 0` (`integral_centeredProfile_sub_firstOrderProfile_eq_zero`, graph node
  `prop:stationary-profile#zero-mass`).

The source fixes `ε > 0`; both targets hold for every `ε ≠ 0`. The density `ρ` enters only
through its frozen class `IsKineticStationaryDensity` (`Defs`): its smoothness (`hρ.1`) and its
equation (`hρ.2.2.1`) here, and its normalization in the cited zero-mass identity. The solution
`u` enters only through its hypothesis `hu`. Its smoothness and periodicity come from its frozen
solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`); its equation and its
normalization are used by the cited profile equation and zero-mass identity. Positivity of `u` is
not used. Nothing here assumes the Krein–Rutman theorem, the strong maximum principle, elliptic
regularity, or the existence or uniqueness of the solution.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Linearity of `𝒯` and `L` -/

/-- `𝒯` is linear on `C¹` functions: `𝒯(F − G) = 𝒯F − 𝒯G`, by the expanded form
`eq:T-decomposition`, which is linear in the function. -/
private theorem transportOperator_fun_sub {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {F G : Vec n × Vec n → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (p : Vec n × Vec n) :
    transportOperator b (fun q => F q - G q) p =
      transportOperator b F p - transportOperator b G p := by
  obtain ⟨x, y⟩ := p
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have ex : fderiv ℝ (fun x' => F (x', y) - G (x', y)) x =
      fderiv ℝ (fun x' => F (x', y)) x - fderiv ℝ (fun x' => G (x', y)) x :=
    fderiv_fun_sub ((hFd _).comp x (differentiableAt_fun_id.prodMk (differentiableAt_const _)))
      ((hGd _).comp x (differentiableAt_fun_id.prodMk (differentiableAt_const _)))
  have ey : fderiv ℝ (fun y' => F (x, y') - G (x, y')) y =
      fderiv ℝ (fun y' => F (x, y')) y - fderiv ℝ (fun y' => G (x, y')) y :=
    fderiv_fun_sub ((hFd _).comp y ((differentiableAt_const _).prodMk differentiableAt_fun_id))
      ((hGd _).comp y ((differentiableAt_const _).prodMk differentiableAt_fun_id))
  rw [transportOperator_eq_decomposition hb (hF.sub hG), transportOperator_eq_decomposition hb hF,
    transportOperator_eq_decomposition hb hG]
  dsimp only
  simp only [inner_gradient_right, ex, ey, sub_apply, conj_trivial]
  ring

/-- `L(F − G) = LF − LG` for functions `F` and `G` with `C²` velocity fibers: `L = Δ_y − y·∇_y`
differentiates only in `y`. -/
private theorem ornsteinUhlenbeck_fun_sub {F G : Vec n × Vec n → ℝ} {p : Vec n × Vec n}
    (hF : ContDiff ℝ 2 fun y => F (p.1, y)) (hG : ContDiff ℝ 2 fun y => G (p.1, y)) :
    ornsteinUhlenbeck (fun q => F q - G q) p = ornsteinUhlenbeck F p - ornsteinUhlenbeck G p := by
  have hΔ : Δ (fun y => F (p.1, y) - G (p.1, y)) p.2 =
      Δ (fun y => F (p.1, y)) p.2 - Δ (fun y => G (p.1, y)) p.2 :=
    hF.contDiffAt.laplacian_sub hG.contDiffAt
  have hD : fderiv ℝ (fun y => F (p.1, y) - G (p.1, y)) p.2 =
      fderiv ℝ (fun y => F (p.1, y)) p.2 - fderiv ℝ (fun y => G (p.1, y)) p.2 :=
    fderiv_fun_sub (hF.differentiable (by norm_num) p.2) (hG.differentiable (by norm_num) p.2)
  show Δ (fun y => F (p.1, y) - G (p.1, y)) p.2
      - ⟪p.2, ∇ (fun y => F (p.1, y) - G (p.1, y)) p.2⟫ =
    (Δ (fun y => F (p.1, y)) p.2 - ⟪p.2, ∇ (fun y => F (p.1, y)) p.2⟫)
      - (Δ (fun y => G (p.1, y)) p.2 - ⟪p.2, ∇ (fun y => G (p.1, y)) p.2⟫)
  simp only [hΔ, inner_gradient_right, hD, sub_apply, conj_trivial]
  ring

/-! ## Smoothness of the two profiles -/

/-- The centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` of a smooth `ρ` is smooth when `b` is,
since `M` is smooth and positive. -/
private theorem contDiff_centeredProfile {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {ρ : Vec n × Vec n → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (centeredProfile b ρ) :=
  (hρ.comp (contDiff_fst.prodMk ((hb.comp contDiff_fst).add contDiff_snd))).fun_div
    (contDiff_maxwellian.comp contDiff_snd) fun p => (maxwellian_pos p.2).ne'

/-- The corrector `g[a]` of a smooth density is smooth in `(x, y)`: it is built from `a`, `∇ₓ a`,
`c = (D_x b) b` and `S` by sums and products with polynomials in `y`. -/
private theorem contDiff_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (kineticCorrector b a (∇ a)) := by
  have hJ (i j : Fin n) : ContDiff ℝ ∞ fun x => jacobianEntry b x i j :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
      ((contDiff_infty_iff_fderiv.1 hb).2.clm_apply
        (contDiff_const (c := EuclideanSpace.single j (1 : ℝ))))
  have hS (i j : Fin n) : ContDiff ℝ ∞ fun x => strainRate b x i j :=
    ((hJ i j).add (hJ j i)).div_const 2
  have hw : ContDiff ℝ ∞ fun x => ∇ a x + a x • acceleration b x :=
    (contDiff_gradient ha).add (ha.smul (contDiff_acceleration hb))
  have hH (i j : Fin n) : ContDiff ℝ ∞ fun y : Vec n => hermiteQuadratic y i j := by
    unfold hermiteQuadratic
    fun_prop
  exact ((ContDiff.inner ℝ contDiff_snd (hw.comp contDiff_fst)).neg).sub
    ((contDiff_const.mul (ha.comp contDiff_fst)).mul (ContDiff.sum fun i _ => ContDiff.sum
      fun j _ => ((hH i j).comp contDiff_snd).mul ((hS i j).comp contDiff_fst)))

/-- The first-order profile `a + ε g[a]` of a smooth density `a` is smooth in `(x, y)`, for
every `ε`. -/
private theorem contDiff_firstOrderProfile {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ε : ℝ) : ContDiff ℝ ∞ (firstOrderProfile b ε a) := by
  have hf : firstOrderProfile b ε a = fun q => a q.1 + ε * kineticCorrector b a (∇ a) q := rfl
  rw [hf]
  exact (ha.comp contDiff_fst).add (contDiff_const.mul (contDiff_kineticCorrector hb ha))

/-! ## The error equation -/

/-- **The error equation** `eq:stationary-error-equation`, first identity (graph node
`prop:stationary-profile`; l.1552–1558, proof l.1581–1582): for a normalized stationary kinetic
density `ρ` and a normalized smooth solution `u` of the corrected approximation, with the same
`b` and `ε ≠ 0`, the error `h = φ − f`, where `φ` is the centered profile of `ρ` and
`f = u + ε g[u]`, satisfies `𝒯h − ε⁻¹Lh = −εR` with `R = G u + 𝒯 g[u]`. -/
theorem transportOperator_sub_ornsteinUhlenbeck_centeredProfile_sub_firstOrderProfile
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ}
    (hε : ε ≠ 0) {ρ : Vec n × Vec n → ℝ} (hρ : IsKineticStationaryDensity b ε ρ)
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) (p : Vec n × Vec n) :
    transportOperator b (fun q => centeredProfile b ρ q - firstOrderProfile b ε u q) p
        - ε⁻¹ * ornsteinUhlenbeck (fun q => centeredProfile b ρ q - firstOrderProfile b ε u q) p =
      -(ε * stationaryResidual b u p) := by
  have hφ : ContDiff ℝ ∞ (centeredProfile b ρ) := contDiff_centeredProfile hb hρ.1
  have hf : ContDiff ℝ ∞ (firstOrderProfile b ε u) := contDiff_firstOrderProfile hb hu.1 ε
  have hφ₂ : ContDiff ℝ 2 fun y => centeredProfile b ρ (p.1, y) :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hf₂ : ContDiff ℝ 2 fun y => firstOrderProfile b ε u (p.1, y) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  rw [transportOperator_fun_sub (hb.of_le (by simp)) (hφ.of_le (by simp)) (hf.of_le (by simp)),
    ornsteinUhlenbeck_fun_sub hφ₂ hf₂]
  linear_combination transportOperator_sub_ornsteinUhlenbeck_centeredProfile hb hρ.1 hρ.2.2.1 p
    - IsCorrectedStationaryDensity.transportOperator_firstOrderProfile_sub hb hb_div hε hu p

/-! ## The proposition -/

/-- **The first-order profile, the exact residual and the error equation** (graph node
`prop:stationary-profile`, l.1538–1559, proof l.1561–1585): for a normalized stationary kinetic
density `ρ` and a normalized smooth solution `u` of the corrected approximation, with the same
`b` and `ε ≠ 0`, the profile `f = u + ε g[u]` satisfies `Π f = u`, its flux is `eq:Q-flux` with
`a = u`, `𝒯f − ε⁻¹Lf = εR` and `ΠR = 0` (`eq:stationary-profile-residual`); and the error
`h = φ − f`, where `φ` is the centered profile of `ρ`, satisfies `𝒯h − ε⁻¹Lh = −εR` and
`∫_{𝕋ⁿ × ℝⁿ} h M dx dy = 0` (`eq:stationary-error-equation`). -/
theorem stationary_profile_identities {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} (hε : ε ≠ 0)
    {ρ : Vec n × Vec n → ℝ} (hρ : IsKineticStationaryDensity b ε ρ) {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) :
    (∀ x, maxwellianProjection (firstOrderProfile b ε u) x = u x) ∧
      (∀ x, ∫ y : Vec n, (maxwellian y * firstOrderProfile b ε u (x, y)) • (b x + y) =
        u x • correctedDrift b ε x - ε • ∇ u x) ∧
      (∀ p, transportOperator b (firstOrderProfile b ε u) p
          - ε⁻¹ * ornsteinUhlenbeck (firstOrderProfile b ε u) p = ε * stationaryResidual b u p) ∧
      (∀ x, maxwellianProjection (stationaryResidual b u) x = 0) ∧
      (∀ p, transportOperator b (fun q => centeredProfile b ρ q - firstOrderProfile b ε u q) p
          - ε⁻¹ * ornsteinUhlenbeck (fun q => centeredProfile b ρ q - firstOrderProfile b ε u q) p
          = -(ε * stationaryResidual b u p)) ∧
      ∫ p, (centeredProfile b ρ p - firstOrderProfile b ε u p) ∂gaussianPhaseMeasure = 0 :=
  ⟨maxwellianProjection_firstOrderProfile b ε u,
    integral_maxwellian_mul_firstOrderProfile_smul b ε u,
    IsCorrectedStationaryDensity.transportOperator_firstOrderProfile_sub hb hb_div hε hu,
    maxwellianProjection_stationaryResidual hb hb_per hb_div hu.1 hu.2.1,
    transportOperator_sub_ornsteinUhlenbeck_centeredProfile_sub_firstOrderProfile hb hb_div hε hρ
      hu,
    integral_centeredProfile_sub_firstOrderProfile_eq_zero hb hb_per hρ hu⟩

end StationaryKFP
