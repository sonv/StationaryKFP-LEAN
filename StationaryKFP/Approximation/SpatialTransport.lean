/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Gaussian.Basic
import all StationaryKFP.Gaussian.Moments  -- for its private polynomial-growth and moment lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Transport of a spatial density

Graph node `eq:T-spatial-density` of `main-ndim-projection.tex` (commit `1f1676f`, l.1323–1331):
for an incompressible `C¹` drift `b` and a `C¹` spatial density `a = a(x)`, the transport
operator `𝒯f = M⁻¹ ∇ₓ^{(v)}·(v M f)` (l.1125–1129) acts on `a` by
`𝒯a = ∇ₓ·(b a) + y·(∇ₓa + c a) + a (y⊗y − Id) : D_x b`, and the last two terms have zero Gaussian
average. Here `c = (D_x b) b` is the acceleration and the colon is the Frobenius product.

- `transportOperator_fun_fst`: the display `eq:T-spatial-density` (l.1323–1330).
- `maxwellianProjection_inner_snd` and `maxwellianProjection_mul_sum_hermiteQuadratic`: the zero
  Gaussian averages of the last two terms (l.1331), for arbitrary coefficients in `x`.
- `maxwellianProjection_transportOperator_fun_fst`: consequently `Π𝒯a = ∇ₓ·(b a)`, the
  consequence of the node that `eq:corrector-cell-problem` (l.1312–1317) uses.
- `integral_maxwellian_smul_eq_zero`: the vector first moment `∫ y M(y) dy = 0` of the standard
  Gaussian (the first moments of graph node `ext:gaussian-moments`, l.1360–1366, in vector form),
  for later consumers.

The source calls the display "a direct calculation" from `∇ₓ·b = 0`. We take the expanded form
`eq:T-decomposition` (`transportOperator_eq_decomposition`, l.1130–1137) with `f = a`: since
`∇_y a = 0`, it gives `𝒯a = (b + y)·∇ₓa + W a`, where `W = y·𝓑 = y·c + y·(D_x b) y`
(`eq:B-W-def`, l.1120–1124, and l.1302). Incompressibility enters twice: in the product rule
`∇ₓ·(b a) = b·∇ₓa + a ∇ₓ·b = b·∇ₓa`, and in `tr(D_x b) = ∇ₓ·b = 0`, which turns
`y·(D_x b) y = (y⊗y) : D_x b` into `(y⊗y − Id) : D_x b`. The zero averages are the Gaussian
moments `∫ yᵢ M dy = 0` and `∫ (yᵢyⱼ − δᵢⱼ) M dy = 0`; the first holds since `y ↦ ⟪y, w⟫` is odd.
-/

public section

open MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## The transport of a spatial density -/

/-- The product rule `∇·(h F) = ∇h·F + h ∇·F` for the divergence. -/
private theorem divergence_smul_eq {h : Vec n → ℝ} {F : Vec n → Vec n} {x : Vec n}
    (hh : DifferentiableAt ℝ h x) (hF : DifferentiableAt ℝ F x) :
    divergence (fun x' => h x' • F x') x = fderiv ℝ h x (F x) + h x * divergence F x := by
  have hv : F x = ∑ i, F x i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [divergence, divergence, fderiv_fun_smul hh hF]
  conv_rhs => rw [hv]
  simp [map_sum, Finset.mul_sum, Finset.sum_add_distrib, mul_comm, add_comm]

/-- A linear map on `ℝⁿ` in coordinates: `T y = ∑ⱼ yⱼ T eⱼ`. -/
private theorem continuousLinearMap_apply_eq_sum (T : Vec n →L[ℝ] Vec n) (y : Vec n) :
    T y = ∑ j, y j • T (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
  simp [map_sum]

/-- The quadratic form of the Jacobian in coordinates, `y·(D_x b) y = ∑ᵢ ∑ⱼ yᵢ yⱼ (D_x b)ᵢⱼ`. -/
private theorem inner_fderiv_apply_self (b : Vec n → Vec n) (x y : Vec n) :
    ⟪y, fderiv ℝ b x y⟫ = ∑ i, ∑ j, y i * y j * jacobianEntry b x i j := by
  have h (j : Fin n) : ⟪y, y j • fderiv ℝ b x (EuclideanSpace.single j 1)⟫ =
      ∑ i, y i * y j * jacobianEntry b x i j := by
    rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [jacobianEntry, RCLike.inner_apply, conj_trivial]
    ring
  rw [continuousLinearMap_apply_eq_sum, inner_sum, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_comm]

/-- Since `tr(D_x b) = ∇ₓ·b`, `(y⊗y − Id) : D_x b = (y⊗y) : D_x b − ∇ₓ·b`. -/
private theorem sum_hermiteQuadratic_mul_jacobianEntry (b : Vec n → Vec n) (x y : Vec n) :
    ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j =
      ∑ i, ∑ j, y i * y j * jacobianEntry b x i j - divergence b x := by
  simp only [hermiteQuadratic, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- **The transport of a spatial density** (graph node `eq:T-spatial-density`;
`main-ndim-projection.tex` l.1323–1330): for an incompressible `C¹` drift `b` and a `C¹` density
`a = a(x)`, regarded as a function of `(x, y)` independent of `y`,
`𝒯a = ∇ₓ·(b a) + y·(∇ₓa + c a) + a (y⊗y − Id) : D_x b`, where `c = (D_x b) b` is the acceleration,
`(D_x b)ᵢⱼ = ∂ⱼbᵢ` is `jacobianEntry` and the colon is the Frobenius product. -/
theorem transportOperator_fun_fst {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {a : Vec n → ℝ} (ha : ContDiff ℝ 1 a)
    (p : Vec n × Vec n) :
    transportOperator b (fun q => a q.1) p =
      divergence (fun x' => a x' • b x') p.1
        + ⟪p.2, ∇ a p.1 + a p.1 • acceleration b p.1⟫
        + a p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * jacobianEntry b p.1 i j := by
  obtain ⟨x, y⟩ := p
  have ha' : ContDiff ℝ 1 fun q : Vec n × Vec n => a q.1 := ha.comp contDiff_fst
  rw [transportOperator_eq_decomposition hb ha' (x, y)]
  dsimp only
  rw [gradient_fun_const, inner_zero_right, sub_zero,
    divergence_smul_eq (ha.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x),
    hb_div x, sum_hermiteQuadratic_mul_jacobianEntry, hb_div x, ← inner_fderiv_apply_self,
    ← inner_gradient_left, transportWeight, transportCoeff, map_add, inner_add_right,
    inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm (b x)]
  simp only [acceleration]
  ring

/-! ## The zero Gaussian averages -/

/-- The vector first moment of the standard Gaussian vanishes, `∫ y M(y) dy = 0`: the first
moments `∫ yᵢ M dy = 0` of graph node `ext:gaussian-moments` (`main-ndim-projection.tex`
l.1360–1366) in vector form, which give the zero Gaussian average of `y·(∇ₓa + c a)` in
`eq:T-spatial-density` (l.1331). It follows from the symmetry `M(−y) = M(y)`; no integrability is
needed, since `∫ f(−y) dy = ∫ f(y) dy` for every integrand. -/
theorem integral_maxwellian_smul_eq_zero : ∫ y : Vec n, maxwellian y • y = 0 := by
  have h := integral_neg_eq_self (fun y : Vec n => maxwellian y • y) volume
  have hneg : ∀ y : Vec n, maxwellian (-y) • (-y) = -(maxwellian y • y) := by
    intro y
    rw [maxwellian_neg, smul_neg]
  simp only [hneg, integral_neg] at h
  set I := ∫ y : Vec n, maxwellian y • y
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel I
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The first-degree term `y·w(x)` of `eq:T-spatial-density` has zero Gaussian average,
`Π(y·w) = 0` (graph node `eq:T-spatial-density`, `main-ndim-projection.tex` l.1331): the odd
moments `∫ yᵢ M dy = 0` of `ext:gaussian-moments`. It holds for every vector field `w`, in
particular for `w = ∇ₓa + c a`. -/
theorem maxwellianProjection_inner_snd (w : Vec n → Vec n) (x : Vec n) :
    maxwellianProjection (fun q => ⟪q.2, w q.1⟫) x = 0 := by
  simp only [maxwellianProjection]
  exact integral_mul_maxwellian_of_odd (F := fun y => ⟪y, w x⟫) fun y => inner_neg_left y (w x)

/-- The integrand `c (y⊗y − Id) : A M` as a combination of the Gaussian moments of the Hermite
polynomials `yᵢyⱼ − δᵢⱼ`. -/
private theorem mul_sum_hermiteQuadratic_mul_maxwellian_eq (c : ℝ) (A : Fin n → Fin n → ℝ)
    (y : Vec n) :
    (c * ∑ i, ∑ j, hermiteQuadratic y i j * A i j) * maxwellian y =
      c * ∑ i, ∑ j, A i j * (hermiteQuadratic y i j * maxwellian y) := by
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Each row `∑ⱼ Aᵢⱼ (yᵢyⱼ − δᵢⱼ) M` is integrable. -/
private theorem integrable_sum_mul_hermiteQuadratic_mul_maxwellian (A : Fin n → Fin n → ℝ)
    (i : Fin n) :
    Integrable fun y : Vec n => ∑ j, A i j * (hermiteQuadratic y i j * maxwellian y) :=
  integrable_finsetSum _ fun j _ => (PolyGrowth.hermite i j).integrable.const_mul _

/-- `c (y⊗y − Id) : A M` is integrable. -/
private theorem integrable_mul_sum_hermiteQuadratic_mul_maxwellian (c : ℝ)
    (A : Fin n → Fin n → ℝ) :
    Integrable fun y : Vec n => (c * ∑ i, ∑ j, hermiteQuadratic y i j * A i j) * maxwellian y := by
  simp only [mul_sum_hermiteQuadratic_mul_maxwellian_eq]
  exact (integrable_finsetSum _ fun i _ =>
    integrable_sum_mul_hermiteQuadratic_mul_maxwellian A i).const_mul _

/-- The second-degree term `a (y⊗y − Id) : D_x b` of `eq:T-spatial-density` has zero Gaussian
average (graph node `eq:T-spatial-density`, `main-ndim-projection.tex` l.1331): the moments
`∫ (yᵢyⱼ − δᵢⱼ) M dy = 0` of `ext:gaussian-moments`. It holds for every coefficient `c(x)` and every
matrix field `A(x)`, in particular for `c = a` and `A = D_x b`. -/
theorem maxwellianProjection_mul_sum_hermiteQuadratic (c : Vec n → ℝ)
    (A : Vec n → Fin n → Fin n → ℝ) (x : Vec n) :
    maxwellianProjection (fun q => c q.1 * ∑ i, ∑ j, hermiteQuadratic q.2 i j * A q.1 i j) x =
      0 := by
  simp only [maxwellianProjection, mul_sum_hermiteQuadratic_mul_maxwellian_eq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    integrable_sum_mul_hermiteQuadratic_mul_maxwellian (A x) i]
  have h (i : Fin n) :
      ∫ y : Vec n, ∑ j, A x i j * (hermiteQuadratic y i j * maxwellian y) = 0 := by
    rw [integral_finsetSum _ fun j _ => (PolyGrowth.hermite i j).integrable.const_mul _]
    simp only [integral_const_mul, integral_hermiteQuadratic_mul_maxwellian, mul_zero,
      Finset.sum_const_zero]
  simp only [h, Finset.sum_const_zero, mul_zero]

/-- `y ↦ y·v` grows at most linearly. -/
private theorem polyGrowth_inner (v : Vec n) : PolyGrowth fun y : Vec n => ⟪y, v⟫ := by
  refine ⟨continuous_id.inner continuous_const, 1, ‖v‖, fun y => ?_⟩
  calc |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
    _ ≤ ‖v‖ * (1 + ‖y‖) ^ 1 := by nlinarith [norm_nonneg y, norm_nonneg v]

/-- **The Gaussian average of the transport of a spatial density**, `Π𝒯a = ∇ₓ·(b a)` (graph node
`eq:T-spatial-density`, `main-ndim-projection.tex` l.1323–1331): by `eq:T-spatial-density`, the
last two terms of `𝒯a` have zero Gaussian average, and `Π` fixes functions of `x` alone. -/
theorem maxwellianProjection_transportOperator_fun_fst {b : Vec n → Vec n}
    (hb : ContDiff ℝ 1 b) (hb_div : ∀ x, divergence b x = 0) {a : Vec n → ℝ}
    (ha : ContDiff ℝ 1 a) (x : Vec n) :
    maxwellianProjection (transportOperator b (fun q => a q.1)) x =
      divergence (fun x' => a x' • b x') x := by
  have h₁ : Integrable fun y : Vec n => divergence (fun x' => a x' • b x') x * maxwellian y :=
    (PolyGrowth.const _).integrable
  have h₂ : Integrable fun y : Vec n =>
      ⟪y, ∇ a x + a x • acceleration b x⟫ * maxwellian y :=
    (polyGrowth_inner _).integrable
  have h₃ := integrable_mul_sum_hermiteQuadratic_mul_maxwellian (a x) (jacobianEntry b x)
  have e (y : Vec n) : transportOperator b (fun q => a q.1) (x, y) * maxwellian y =
      (divergence (fun x' => a x' • b x') x * maxwellian y
        + ⟪y, ∇ a x + a x • acceleration b x⟫ * maxwellian y)
        + (a x * ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j) * maxwellian y := by
    rw [transportOperator_fun_fst hb hb_div ha (x, y)]
    ring
  have z₁ : ∫ y : Vec n, ⟪y, ∇ a x + a x • acceleration b x⟫ * maxwellian y = 0 :=
    maxwellianProjection_inner_snd (fun x' => ∇ a x' + a x' • acceleration b x') x
  have z₂ : ∫ y : Vec n,
      (a x * ∑ i, ∑ j, hermiteQuadratic y i j * jacobianEntry b x i j) * maxwellian y = 0 :=
    maxwellianProjection_mul_sum_hermiteQuadratic a (jacobianEntry b) x
  rw [maxwellianProjection, integral_congr_ae (ae_of_all _ e), integral_add (h₁.fun_add h₂) h₃,
    integral_add h₁ h₂, integral_const_mul, integral_maxwellian, z₁, z₂]
  ring

end StationaryKFP
