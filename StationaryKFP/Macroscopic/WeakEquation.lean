/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Torus.WeakIntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The weak stationary equation for `u_ε`

Graph node `eq:stationary-u` of `main-ndim-projection.tex` (commit `1f1676f`, l.1064–1072): the
normalized solution `u_ε` of `eq:stationary-approx` satisfies `𝓛_ε u_ε = 0`, that is
`b·∇ₓu_ε = ε G u_ε` in `H⁻¹(𝕋ⁿ)`, with the weak operators of `eq:weak-operators` (l.648–672) and
`𝓛_ε w = b·∇w − εGw = ∇·(Fw) − εΔw` of `eq:Leps-def` (l.686–692).

Pointwise, `∇·(uF) − εΔu = 0` with `F = b − εc` and `∇·b = 0` give the strong form
`b·∇u = ∇·(ub) = ε ∇·(∇u + uc)`. The integration by parts
`StationaryKFP.integral_inner_mul_weakGradient` against `φ ∈ H¹(𝕋ⁿ)`, applied to the smooth periodic
fields `ub` and `∇u + uc`, turns it into `⟨b·∇u, φ⟩ = ε ⟨Gu, φ⟩`. The remark at l.672 that the
first identity of `eq:weak-operators` uses `∇·b = 0` is the step `∇·(ub) = b·∇u`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Coordinates and derivatives -/

/-- The derivative of a periodic function is periodic. -/
private theorem isPeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Vec n → F} (hw : IsPeriodic w) : IsPeriodic (fderiv ℝ w) := by
  intro z x
  rw [← fderiv_comp_add_right]
  simp only [hw z]

/-- The coordinates of the gradient are the partial derivatives. -/
private theorem gradient_apply (w : Vec n → ℝ) (x : Vec n) (i : Fin n) :
    (∇ w x) i = fderiv ℝ w x (EuclideanSpace.single i 1) := by
  have h := EuclideanSpace.inner_single_left i (1 : ℝ) (∇ w x)
  rw [inner_gradient_right] at h
  simpa using h.symm

/-- The Euclidean inner product in coordinates. -/
private theorem inner_eq_sum (a c : Vec n) : ⟪a, c⟫ = ∑ i, a i * c i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The Laplacian is the sum of the pure second partial derivatives. -/
private theorem laplacian_eq_sum (w : Vec n → ℝ) (x : Vec n) :
    Δ w x = ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- The derivative of a coordinate of a vector field. -/
private theorem hasFDerivAt_coord {b : Vec n → Vec n} {x : Vec n} {B : Vec n →L[ℝ] Vec n}
    (h : HasFDerivAt b B x) (i : Fin n) :
    HasFDerivAt (fun y => b y i) ((EuclideanSpace.proj i).comp B) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x h

/-- The derivative of the partial derivative `x ↦ ∂_u w(x)`. -/
private theorem hasFDerivAt_fderiv_apply {w : Vec n → ℝ} {x : Vec n}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (u : Vec n) :
    HasFDerivAt (fun y => fderiv ℝ w y u) ((fderiv ℝ (fderiv ℝ w) x).flip u) x := by
  simpa using hw.hasFDerivAt.clm_apply (hasFDerivAt_const u x)

/-! ### The divergence -/

private theorem divergence_add {F G : Vec n → Vec n} {x : Vec n} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y + G y) x = divergence F x + divergence G x := by
  simp only [divergence, fderiv_fun_add hF hG, add_apply, WithLp.ofLp_add, Pi.add_apply,
    Finset.sum_add_distrib]

private theorem divergence_sub_smul {F G : Vec n → Vec n} {x : Vec n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (c : ℝ) :
    divergence (fun y => F y - c • G y) x = divergence F x - c * divergence G x := by
  have h : fderiv ℝ (fun y => F y - c • G y) x = fderiv ℝ F x - c • fderiv ℝ G x :=
    (hF.hasFDerivAt.sub (hG.hasFDerivAt.const_smul c)).fderiv
  simp only [divergence, h, sub_apply, smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The product rule `∇·(f F) = F·∇f + f ∇·F`. -/
private theorem divergence_smul {f : Vec n → ℝ} {F : Vec n → Vec n} {x : Vec n}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => f y • F y) x = ⟪F x, ∇ f x⟫ + f x * divergence F x := by
  simp only [divergence, fderiv_fun_smul hf hF, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, inner_eq_sum,
    gradient_apply]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _) rfl

/-- `Δu = ∇·∇u`. -/
private theorem laplacian_eq_divergence_gradient {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Vec n) : Δ u x = divergence (∇ u) x := by
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hu).2
  have hgrad : ContDiff ℝ ∞ (∇ u) :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp hDu
  rw [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : (fun y => (∇ u y) j) = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) :=
    funext fun y => gradient_apply u y j
  have h1 := (hasFDerivAt_coord ((hgrad.differentiable (by simp)) x).hasFDerivAt j).fderiv
  have h2 := (hasFDerivAt_fderiv_apply ((hDu.differentiable (by simp)) x)
    (EuclideanSpace.single j 1)).fderiv
  rw [hcoord] at h1
  rw [h1] at h2
  have h3 := congrArg (fun L : Vec n →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h2
  simpa using h3.symm

/-! ### The weak stationary equation -/

/-- **The stationary corrected equation in weak form** (graph node `eq:stationary-u`,
`main-ndim-projection.tex` l.1064–1072, with `eq:weak-operators` at l.664–671 and `eq:Leps-def`
at l.686–692). For smooth, `ℤⁿ`-periodic, divergence-free `b`, a normalized stationary density
`u` of `eq:stationary-approx` satisfies `b·∇ₓu = ε G u` in `H⁻¹(𝕋ⁿ)`:
`⟨b·∇ₓu, φ⟩ = ε ⟨Gu, φ⟩` for every `φ ∈ H¹(𝕋ⁿ)`. -/
theorem weakTransport_eq_mul_weakDiffusion {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) {φ : Vec n → ℝ} {Dφ : Vec n → Vec n}
    (hφ : IsPeriodicH1With φ Dφ) :
    weakTransport b u φ Dφ = ε * weakDiffusion b u (∇ u) φ Dφ := by
  obtain ⟨hu_smooth, hu_per, hu_eq, -⟩ := hu
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hu_smooth).2
  have hc : ContDiff ℝ ∞ (acceleration b) := hDb.clm_apply hb
  have hgrad : ContDiff ℝ ∞ (∇ u) :=
    (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp hDu
  have hDb_per := isPeriodic_fderiv hb_per
  have hDu_per := isPeriodic_fderiv hu_per
  have hgrad_per : IsPeriodic (∇ u) := fun z x => by
    simp only [gradient, hDu_per z x]
  have hc_per : IsPeriodic (acceleration b) := fun z x => by
    simp only [acceleration, hDb_per z x, hb_per z x]
  -- The strong form `b·∇u = ∇·(ub) = ε ∇·(∇u + uc)`, using `∇·b = 0`.
  have hdiv₁ : ∀ x, divergence (fun y => u y • b y) x = ⟪b x, ∇ u x⟫ := fun x => by
    rw [divergence_smul ((hu_smooth.differentiable (by simp)) x)
      ((hb.differentiable (by simp)) x), hb_div x, mul_zero, add_zero]
  have hstrong : ∀ x, ⟪b x, ∇ u x⟫ =
      ε * divergence (fun y => ∇ u y + u y • acceleration b y) x := fun x => by
    have hux : DifferentiableAt ℝ u x := (hu_smooth.differentiable (by simp)) x
    have hbx : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
    have hcx : DifferentiableAt ℝ (acceleration b) x := (hc.differentiable (by simp)) x
    have hgx : DifferentiableAt ℝ (∇ u) x := (hgrad.differentiable (by simp)) x
    have hF : (fun y => u y • correctedDrift b ε y) =
        fun y => u y • b y - ε • (u y • acceleration b y) := by
      funext y
      simp only [correctedDrift, smul_sub, smul_comm (u y) ε]
    have h := hu_eq x
    have hubx : DifferentiableAt ℝ (fun y => u y • b y) x := hux.smul hbx
    have hucx : DifferentiableAt ℝ (fun y => u y • acceleration b y) x := hux.smul hcx
    rw [stationaryCorrectedOperator, hF, divergence_sub_smul hubx hucx, hdiv₁,
      laplacian_eq_divergence_gradient hu_smooth] at h
    rw [divergence_add hgx hucx]
    linear_combination h
  -- Integrate by parts against `φ`.
  have h₁ := integral_inner_mul_weakGradient (ψ := fun y => u y • b y) (hu_smooth.smul hb)
    (fun z x => by simp only [hu_per z x, hb_per z x]) hφ
  have h₂ := integral_inner_mul_weakGradient
    (ψ := fun y => ∇ u y + u y • acceleration b y) (hgrad.add (hu_smooth.smul hc))
    (fun z x => by simp only [hgrad_per z x, hu_per z x, hc_per z x]) hφ
  have hT : weakTransport b u φ Dφ =
      ∫ x, divergence (fun y => u y • b y) x * φ x ∂torusVolume := by
    rw [weakTransport, ← neg_neg (∫ x, divergence (fun y => u y • b y) x * φ x ∂torusVolume),
      ← h₁]
    simp only [real_inner_smul_left]
  have hD : weakDiffusion b u (∇ u) φ Dφ =
      ∫ x, divergence (fun y => ∇ u y + u y • acceleration b y) x * φ x ∂torusVolume := by
    rw [weakDiffusion, h₂, neg_neg]
  rw [hT, hD, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hdiv₁ x, hstrong x, mul_assoc]

end StationaryKFP
