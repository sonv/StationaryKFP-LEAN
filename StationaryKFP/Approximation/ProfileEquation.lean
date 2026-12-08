/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Approximation.CellProblem
import StationaryKFP.Approximation.CorrectorFlux
import StationaryKFP.Approximation.SpatialTransport
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.StationaryFlux
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The first-order profile: mass, flux and the profile equation

This module formalizes two graph nodes of `prop:stationary-profile` in
`main-ndim-projection.tex` (commit `1f1676f`) for the first-order profile `f = a + ε g[a]`
(`firstOrderProfile`), where `g[a]` is the kinetic corrector of the density `a` with its gradient
`∇ₓ a`:
- `prop:stationary-profile#mass-flux` (statement l.1540–1541, proof l.1562):
  `maxwellianProjection_firstOrderProfile` (`Π (a + ε g[a]) = a`) and
  `integral_maxwellian_mul_firstOrderProfile_smul` (the flux `∫ (b + y) M (a + ε g[a]) dy` is
  `F a − ε ∇ₓ a` of `eq:Q-flux`). Both hold for every function `a`, every `b` and every `ε`; they
  are `integral_maxwellian_mul_profile` and `integral_maxwellian_mul_profile_smul`
  (`StationaryKFP.Approximation.CorrectorFlux`, graph node `eq:Q-flux`) at `Da = ∇ₓ a`.
- `prop:stationary-profile#profile-equation` (statement l.1543–1547, proof l.1563–1573):
  `transportOperator_firstOrderProfile_sub` gives
  `(𝒯 − ε⁻¹ L)(a + ε g[a]) = ∇ₓ·(b a) + ε 𝒯 g[a]` for every smooth density `a`, every smooth
  incompressible `b` and every `ε ≠ 0`, and
  `IsCorrectedStationaryDensity.transportOperator_firstOrderProfile_sub` gives the first identity
  `(𝒯 − ε⁻¹ L) f_∞^ε = ε R_u^ε` of `eq:stationary-profile-residual` for a normalized smooth
  solution `u` of `eq:stationary-approx`, where `R = G u + 𝒯 g[u]` (`stationaryResidual`).

The proof of the profile equation is that of the source (l.1563–1570). The transport operator is
linear on `C¹` functions, by its expanded form `eq:T-decomposition`
(`transportOperator_eq_decomposition`), and `L = Δ_y − y·∇_y` is linear on functions with `C²`
velocity fibers; `L a = 0`, since `a` does not depend on `y`. The cell problem
`L g[a] = 𝒯 a − Π 𝒯 a` (`ornsteinUhlenbeck_kineticCorrector_eq_sub`, graph node
`eq:corrector-cell-problem`) and `Π 𝒯 a = ∇ₓ·(b a)`
(`maxwellianProjection_transportOperator_fun_fst`, graph node `eq:T-spatial-density`) then give
`(𝒯 − ε⁻¹ L)(a + ε g[a]) = 𝒯 a − L g[a] + ε 𝒯 g[a] = ∇ₓ·(b a) + ε 𝒯 g[a]`. The corrector is smooth
in `(x, y)`: it is built from `a`, `∇ₓ a`, `c = (D_x b) b` and the strain rate `S` by sums and
products with polynomials in `y`. For the solution, the last step (l.1571–1573) is
`∇ₓ·(b u) = b·∇ₓ u + u ∇ₓ·b = b·∇ₓ u = ε ∇ₓ·(∇ₓ u + c u) = ε G u`, the strong form
`eq:stationary-u` of the equation (`inner_gradient_eq_mul_divergence`).

The smoothness of the solution `u` is part of its frozen solution class
`IsCorrectedStationaryDensity` (`Defs`); its positivity is not used. Nothing here assumes the
Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the existence or
uniqueness of the solution: the solution enters only through its hypothesis `hu`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## The mass and the flux of the first-order profile -/

/-- **The spatial density of the first-order profile** (graph node
`prop:stationary-profile#mass-flux`; `prop:stationary-profile`, l.1540; proof l.1562):
`Π (a + ε g[a]) = a`, since `Π g[a] = 0`. For `a = u_ε` this is `Π f_∞^ε = u_ε`. It holds for
every function `a`, every `b` and every `ε`. -/
theorem maxwellianProjection_firstOrderProfile (b : Vec n → Vec n) (ε : ℝ) (a : Vec n → ℝ)
    (x : Vec n) : maxwellianProjection (firstOrderProfile b ε a) x = a x :=
  calc maxwellianProjection (firstOrderProfile b ε a) x
      = ∫ y : Vec n, maxwellian y * (a x + ε * kineticCorrector b a (∇ a) (x, y)) :=
        integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    _ = a x := integral_maxwellian_mul_profile b a (∇ a) ε x

/-- **The flux of the first-order profile** (graph node `prop:stationary-profile#mass-flux`;
`prop:stationary-profile`, l.1540–1541, with `eq:Q-flux`; proof l.1562):
`∫ (b + y) M (a + ε g[a]) dy = F a − ε ∇ₓ a`, where `F = b − ε c`. It holds for every function
`a`, every `b` and every `ε`. -/
theorem integral_maxwellian_mul_firstOrderProfile_smul (b : Vec n → Vec n) (ε : ℝ)
    (a : Vec n → ℝ) (x : Vec n) :
    ∫ y : Vec n, (maxwellian y * firstOrderProfile b ε a (x, y)) • (b x + y) =
      a x • correctedDrift b ε x - ε • ∇ a x :=
  integral_maxwellian_mul_profile_smul b a (∇ a) ε x

/-! ## Linearity of `𝒯` and `L` -/

/-- `𝒯` is linear on `C¹` functions: `𝒯(F + c G) = 𝒯F + c 𝒯G`, by the expanded form
`eq:T-decomposition`, which is linear in the function. -/
private theorem transportOperator_add_const_mul {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {F G : Vec n × Vec n → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (c : ℝ)
    (p : Vec n × Vec n) :
    transportOperator b (fun q => F q + c * G q) p =
      transportOperator b F p + c * transportOperator b G p := by
  obtain ⟨x, y⟩ := p
  have hFG : ContDiff ℝ 1 fun q => F q + c * G q := hF.add (contDiff_const.mul hG)
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hFx : DifferentiableAt ℝ (fun x' => F (x', y)) x :=
    (hFd _).comp x (differentiableAt_fun_id.prodMk (differentiableAt_const _))
  have hGx : DifferentiableAt ℝ (fun x' => G (x', y)) x :=
    (hGd _).comp x (differentiableAt_fun_id.prodMk (differentiableAt_const _))
  have hFy : DifferentiableAt ℝ (fun y' => F (x, y')) y :=
    (hFd _).comp y ((differentiableAt_const _).prodMk differentiableAt_fun_id)
  have hGy : DifferentiableAt ℝ (fun y' => G (x, y')) y :=
    (hGd _).comp y ((differentiableAt_const _).prodMk differentiableAt_fun_id)
  have ex : fderiv ℝ (fun x' => F (x', y) + c * G (x', y)) x =
      fderiv ℝ (fun x' => F (x', y)) x + c • fderiv ℝ (fun x' => G (x', y)) x := by
    rw [fderiv_fun_add hFx (hGx.const_mul c), fderiv_const_mul hGx]
  have ey : fderiv ℝ (fun y' => F (x, y') + c * G (x, y')) y =
      fderiv ℝ (fun y' => F (x, y')) y + c • fderiv ℝ (fun y' => G (x, y')) y := by
    rw [fderiv_fun_add hFy (hGy.const_mul c), fderiv_const_mul hGy]
  rw [transportOperator_eq_decomposition hb hFG, transportOperator_eq_decomposition hb hF,
    transportOperator_eq_decomposition hb hG]
  dsimp only
  simp only [inner_gradient_right, ex, ey, add_apply, smul_apply, smul_eq_mul, conj_trivial]
  ring

/-- `L(a + c g) = c L g` for a function `a` of `x` alone and a function `g` with `C²` velocity
fibers: `L = Δ_y − y·∇_y` differentiates only in `y`, so it is linear and `L a = 0`. -/
private theorem ornsteinUhlenbeck_fun_fst_add_const_mul {a : Vec n → ℝ}
    {g : Vec n × Vec n → ℝ} {p : Vec n × Vec n} (hg : ContDiff ℝ 2 fun y => g (p.1, y)) (c : ℝ) :
    ornsteinUhlenbeck (fun q => a q.1 + c * g q) p = c * ornsteinUhlenbeck g p := by
  have hfun : (fun y => a p.1 + c * g (p.1, y)) = (fun _ => a p.1) + c • fun y => g (p.1, y) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hΔ : Δ (fun y => a p.1 + c * g (p.1, y)) p.2 = c * Δ (fun y => g (p.1, y)) p.2 := by
    rw [hfun, ContDiffAt.laplacian_add (f₂ := c • fun y => g (p.1, y)) contDiffAt_const
        (hg.contDiffAt.const_smul c),
      InnerProductSpace.laplacian_smul c hg.contDiffAt, InnerProductSpace.laplacian_const,
      Pi.zero_apply, zero_add, smul_eq_mul]
  have hD : fderiv ℝ (fun y => a p.1 + c * g (p.1, y)) p.2 =
      c • fderiv ℝ (fun y => g (p.1, y)) p.2 := by
    rw [fderiv_const_add, fderiv_const_mul (hg.differentiable (by norm_num) p.2)]
  show Δ (fun y => a p.1 + c * g (p.1, y)) p.2 - ⟪p.2, ∇ (fun y => a p.1 + c * g (p.1, y)) p.2⟫ =
    c * (Δ (fun y => g (p.1, y)) p.2 - ⟪p.2, ∇ (fun y => g (p.1, y)) p.2⟫)
  rw [hΔ, inner_gradient_right, inner_gradient_right, hD]
  simp only [smul_apply, smul_eq_mul, conj_trivial]
  ring

/-! ## Smoothness of the corrector -/

/-- The Jacobian entries `∂ⱼ bᵢ` of a smooth drift are smooth. -/
private theorem contDiff_jacobianEntry {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    ContDiff ℝ ∞ fun x => jacobianEntry b x i j :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
    ((contDiff_infty_iff_fderiv.1 hb).2.clm_apply
      (contDiff_const (c := EuclideanSpace.single j (1 : ℝ))))

/-- The strain-rate entries `Sᵢⱼ` of a smooth drift are smooth. -/
private theorem contDiff_strainRate {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    ContDiff ℝ ∞ fun x => strainRate b x i j :=
  ((contDiff_jacobianEntry hb i j).add (contDiff_jacobianEntry hb j i)).div_const 2

/-- The corrector `g[a]` of a smooth density is smooth in `(x, y)`: it is built from `a`, `∇ₓ a`,
`c = (D_x b) b` and `S` by sums and products with polynomials in `y`. -/
private theorem contDiff_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (kineticCorrector b a (∇ a)) := by
  have hw : ContDiff ℝ ∞ fun x => ∇ a x + a x • acceleration b x :=
    (contDiff_gradient ha).add (ha.smul (contDiff_acceleration hb))
  have hH (i j : Fin n) : ContDiff ℝ ∞ fun y : Vec n => hermiteQuadratic y i j := by
    unfold hermiteQuadratic
    fun_prop
  exact ((ContDiff.inner ℝ contDiff_snd (hw.comp contDiff_fst)).neg).sub
    ((contDiff_const.mul (ha.comp contDiff_fst)).mul (ContDiff.sum fun i _ => ContDiff.sum
      fun j _ => ((hH i j).comp contDiff_snd).mul ((contDiff_strainRate hb i j).comp contDiff_fst)))

/-! ## The profile equation -/

/-- **The first-order profile equation** (graph node `prop:stationary-profile#profile-equation`;
proof of `prop:stationary-profile`, l.1563–1570), for every smooth density `a`, every smooth
incompressible `b` and every `ε ≠ 0`: `(𝒯 − ε⁻¹ L)(a + ε g[a]) = ∇ₓ·(b a) + ε 𝒯 g[a]`. -/
theorem transportOperator_firstOrderProfile_sub {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_div : ∀ x, divergence b x = 0) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) {ε : ℝ}
    (hε : ε ≠ 0) (p : Vec n × Vec n) :
    transportOperator b (firstOrderProfile b ε a) p
        - ε⁻¹ * ornsteinUhlenbeck (firstOrderProfile b ε a) p =
      divergence (fun x' => a x' • b x') p.1
        + ε * transportOperator b (kineticCorrector b a (∇ a)) p := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hg := contDiff_kineticCorrector hb ha
  have hA : ContDiff ℝ 1 fun q : Vec n × Vec n => a q.1 := ha1.comp contDiff_fst
  have hg2 : ContDiff ℝ 2 fun y => kineticCorrector b a (∇ a) (p.1, y) :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hf : firstOrderProfile b ε a = fun q => a q.1 + ε * kineticCorrector b a (∇ a) q := rfl
  rw [hf, transportOperator_add_const_mul hb1 hA (hg.of_le (by simp)) ε p,
    ornsteinUhlenbeck_fun_fst_add_const_mul hg2 ε,
    ornsteinUhlenbeck_kineticCorrector_eq_sub hb1 hb_div ha1 p,
    maxwellianProjection_transportOperator_fun_fst hb1 hb_div ha1 p.1, ← mul_assoc,
    inv_mul_cancel₀ hε, one_mul]
  ring

/-- **The profile equation** `eq:stationary-profile-residual`, first part (graph node
`prop:stationary-profile#profile-equation`; l.1543–1547, proof l.1563–1573): for `ε ≠ 0` and a
normalized smooth solution `u`, `(𝒯 − ε⁻¹ L) f = ε R`, where `f = u + ε g[u]` and
`R = G u + 𝒯 g[u]`. The last step is `∇ₓ·(b u) = b·∇ₓ u = ε G u`, the strong form
`eq:stationary-u` of the equation (l.1571–1573). -/
theorem IsCorrectedStationaryDensity.transportOperator_firstOrderProfile_sub
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ}
    (hε : ε ≠ 0) {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u)
    (p : Vec n × Vec n) :
    transportOperator b (firstOrderProfile b ε u) p
        - ε⁻¹ * ornsteinUhlenbeck (firstOrderProfile b ε u) p =
      ε * stationaryResidual b u p := by
  have hux : DifferentiableAt ℝ u p.1 := (hu.1.differentiable (by simp)) p.1
  have hbx : DifferentiableAt ℝ b p.1 := (hb.differentiable (by simp)) p.1
  have hG : divergence (fun x' => u x' • b x') p.1 = ε * diffusionOperator b u p.1 := by
    rw [divergence_smul hux hbx, hb_div p.1, mul_zero, add_zero]
    exact inner_gradient_eq_mul_divergence hb hb_div hu p.1
  rw [StationaryKFP.transportOperator_firstOrderProfile_sub hb hb_div hu.1 hε p, hG]
  exact (mul_add ε _ _).symm

end StationaryKFP
