/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Macroscopic.CorrectedFlux
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The stationary flux and the strong stationary equation

Graph node `lem:resolvent#stationary-flux` of `main-ndim-projection.tex` (commit `1f1676f`,
l.2030–2032): the stationary flux `J_ε = F u_ε − ε ∇ₓu_ε`, where `F = b − εc` and
`c = (D_x b) b` (l.155–165), satisfies `∇ₓ·J_ε = 𝓛_ε u_ε = 0`. The first equality is the
divergence form `𝓛_ε w = ∇ₓ·(Fw) − εΔₓw` of `eq:Leps-def` (l.686–692), which holds for every
smooth `w`; the second is `eq:stationary-u` (l.1064–1072), which for the smooth `u_ε` of
`IsCorrectedStationaryDensity` is the pointwise equation `eq:stationary-approx` (l.219–231).

The module also gives the pointwise strong form `b·∇ₓu_ε = ε ∇ₓ·(∇ₓu_ε + c u_ε)` of
`eq:stationary-u`, which is the form read at l.1571–1573. Writing
`J_ε = u_ε b − ε (∇ₓu_ε + c u_ε)` and using `∇ₓ·(u_ε b) = b·∇ₓu_ε + u_ε ∇ₓ·b = b·∇ₓu_ε` for
divergence-free `b`, the identity `∇ₓ·J_ε = 0` is exactly this strong form.
-/

public section

open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Coordinates and derivatives -/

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
private theorem hasFDerivAt_coord {F : Vec n → Vec n} {x : Vec n} {B : Vec n →L[ℝ] Vec n}
    (h : HasFDerivAt F B x) (i : Fin n) :
    HasFDerivAt (fun y => F y i) ((EuclideanSpace.proj i).comp B) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x h

/-- The derivative of the partial derivative `x ↦ ∂_v w(x)`. -/
private theorem hasFDerivAt_fderiv_apply {w : Vec n → ℝ} {x : Vec n}
    (hw : DifferentiableAt ℝ (fderiv ℝ w) x) (v : Vec n) :
    HasFDerivAt (fun y => fderiv ℝ w y v) ((fderiv ℝ (fderiv ℝ w) x).flip v) x := by
  simpa using hw.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

/-- The acceleration `c = (D_x b) b` of a smooth flow is smooth. -/
private theorem contDiff_acceleration {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (acceleration b) :=
  (contDiff_infty_iff_fderiv.1 hb).2.clm_apply hb

/-- The corrected drift `F = b − εc` of a smooth flow is smooth. -/
private theorem contDiff_correctedDrift {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ) :
    ContDiff ℝ ∞ (correctedDrift b ε) :=
  hb.sub ((contDiff_acceleration hb).const_smul ε)

/-- The gradient of a smooth function is smooth. -/
private theorem contDiff_gradient {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (∇ u) :=
  (InnerProductSpace.toDual ℝ (Vec n)).symm.contDiff.comp (contDiff_infty_iff_fderiv.1 hu).2

/-! ### The divergence -/

/-- The divergence is linear: `∇·(F − cG) = ∇·F − c ∇·G`. -/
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

/-- `Δu = ∇·∇u` for smooth `u`. -/
private theorem laplacian_eq_divergence_gradient {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Vec n) : Δ u x = divergence (∇ u) x := by
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.1 hu).2
  rw [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : (fun y => (∇ u y) j) = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) :=
    funext fun y => gradient_apply u y j
  have h1 := (hasFDerivAt_coord
    (((contDiff_gradient hu).differentiable (by simp)) x).hasFDerivAt j).fderiv
  have h2 := (hasFDerivAt_fderiv_apply ((hDu.differentiable (by simp)) x)
    (EuclideanSpace.single j 1)).fderiv
  rw [hcoord] at h1
  rw [h1] at h2
  have h3 := congrArg (fun L : Vec n →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h2
  simpa using h3.symm

/-! ### The stationary flux -/

/-- **The divergence of the corrected flux is the corrected operator** (graph node
`lem:resolvent#stationary-flux`, `main-ndim-projection.tex` l.2030–2032, through the divergence
form of `eq:Leps-def` at l.686–692). For smooth `b` and `u`,
`∇ₓ·(F u − ε ∇ₓu) = ∇ₓ·(F u) − εΔₓu = 𝓛_ε u`, where `F = b − εc` (l.155–165). -/
theorem divergence_correctedFlux {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (x : Vec n) :
    divergence (correctedFlux b ε u) x = stationaryCorrectedOperator b ε u x := by
  have hFx : DifferentiableAt ℝ (fun y => u y • correctedDrift b ε y) x :=
    ((hu.smul (contDiff_correctedDrift hb ε)).differentiable (by simp)) x
  have hgx : DifferentiableAt ℝ (∇ u) x :=
    ((contDiff_gradient hu).differentiable (by simp)) x
  have hJ : correctedFlux b ε u = fun y => u y • correctedDrift b ε y - ε • ∇ u y := rfl
  rw [hJ, divergence_sub_smul hFx hgx ε, stationaryCorrectedOperator,
    laplacian_eq_divergence_gradient hu x]

/-- **The stationary flux is divergence free** (graph node `lem:resolvent#stationary-flux`,
`main-ndim-projection.tex` l.2030–2032). For a normalized stationary density `u_ε` of
`eq:stationary-approx`, the stationary flux `J_ε = F u_ε − ε ∇ₓu_ε` satisfies
`∇ₓ·J_ε = 𝓛_ε u_ε = 0`, by `eq:Leps-def` (l.686–692) and `eq:stationary-u` (l.1064–1072). -/
theorem divergence_correctedFlux_eq_zero {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) {ε : ℝ}
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) (x : Vec n) :
    divergence (correctedFlux b ε u) x = 0 :=
  (divergence_correctedFlux hb ε hu.1 x).trans (hu.2.2.1 x)

/-- **The strong form of the stationary equation** (graph node `eq:stationary-u`,
`main-ndim-projection.tex` l.1064–1072, in the pointwise form read at l.1571–1573). For smooth,
divergence-free `b`, a normalized stationary density `u_ε` of `eq:stationary-approx` satisfies
`b·∇ₓu_ε = ∇ₓ·(b u_ε) = ε ∇ₓ·(∇ₓu_ε + c u_ε) = ε G u_ε` at every point: this is
`∇ₓ·J_ε = 0` of `lem:resolvent#stationary-flux` (l.2030–2032) with
`J_ε = u_ε b − ε (∇ₓu_ε + c u_ε)`. -/
theorem inner_gradient_eq_mul_divergence {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_div : ∀ x, divergence b x = 0) {ε : ℝ} {u : Vec n → ℝ}
    (hu : IsCorrectedStationaryDensity b ε u) (x : Vec n) :
    ⟪b x, ∇ u x⟫ = ε * divergence (fun x' => ∇ u x' + u x' • acceleration b x') x := by
  have hux : DifferentiableAt ℝ u x := (hu.1.differentiable (by simp)) x
  have hbx : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
  have hcx : DifferentiableAt ℝ (acceleration b) x :=
    ((contDiff_acceleration hb).differentiable (by simp)) x
  have hgx : DifferentiableAt ℝ (∇ u) x :=
    ((contDiff_gradient hu.1).differentiable (by simp)) x
  have hubx : DifferentiableAt ℝ (fun y => u y • b y) x := hux.smul hbx
  have hGx : DifferentiableAt ℝ (fun y => ∇ u y + u y • acceleration b y) x :=
    hgx.add (hux.smul hcx)
  have hJ : correctedFlux b ε u =
      fun y => u y • b y - ε • (∇ u y + u y • acceleration b y) := by
    funext y
    simp only [correctedFlux, correctedDrift, smul_sub, smul_add, smul_comm (u y) ε]
    abel
  have h := divergence_correctedFlux_eq_zero hb hu x
  rw [hJ, divergence_sub_smul hubx hGx, divergence_smul hux hbx, hb_div x, mul_zero, add_zero,
    sub_eq_zero] at h
  exact h

end StationaryKFP
