/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.SpatialTransport
import StationaryKFP.Approximation.OrnsteinUhlenbeck
import StationaryKFP.Approximation.CorrectorFormula
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The corrector cell problem

Graph node `eq:corrector-cell-problem` of `main-ndim-projection.tex` (commit `1f1676f`,
statement l.1312–1317, proof l.1323–1348): for a spatial density `a = a(x)`, the kinetic corrector
`g[a] = −y·(∇ₓa + c a) − ½ a (y⊗y − Id) : S` of `eq:intro-corrector` (l.334–342) solves the cell
problem `L g[a] = (I − Π)𝒯a`, `Π g[a] = 0`, where `L = Δ_y − y·∇_y` and `Π` are the
Ornstein–Uhlenbeck operator and the Maxwellian projection (l.1082–1088) and `𝒯` is the transport
operator (l.1125–1129).

- `ornsteinUhlenbeck_kineticCorrector`: `L g[a] = y·(∇ₓa + c a) + a (y⊗y − Id) : S`, for arbitrary
  `b`, `a` and gradient field `Da`. At fixed `x`, `g[a]` is a polynomial of degree two in `y`, and
  the Hermite identities `L yᵢ = −yᵢ` (`eq:hermite-1`, l.1332–1336) and
  `L(yᵢyⱼ − δᵢⱼ) = −2(yᵢyⱼ − δᵢⱼ)` (`eq:hermite-2`, l.1337–1341) give `L` on each term.
- `ornsteinUhlenbeck_kineticCorrector_eq_sub`: the first half of the cell problem,
  `L g[a] = 𝒯a − Π𝒯a`, for an incompressible `C¹` drift `b` and a `C¹` density `a` with
  `Da = ∇ₓa`. Written with `D_x b` (`eq:corrector-formula`, l.1343–1350), the two terms of `g[a]`
  are mapped by `L` onto the two terms of `(I − Π)𝒯a` given by `eq:T-spatial-density`
  (l.1323–1331).

The second half, `Π g[a] = 0`, is `maxwellianProjection_kineticCorrector` (graph node
`eq:g-corrector-moments`). Like the source (l.1312–1313, l.1342), we verify the cell problem from
the explicit formula; the uniqueness of its zero-mean solution is neither claimed nor used.

`L` acts on the velocity fiber `y ↦ f(x, y)` at fixed `x`, so it is linear over functions of `x`
on functions with `C²` fibers; this is the linearity of `Δ` and of the gradient.
-/

public section

open scoped Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Linearity of `L` over functions of `x` -/

/-- `L` is additive on functions with `C²` velocity fibers. -/
private theorem ornsteinUhlenbeck_add {f g : Vec n × Vec n → ℝ} {p : Vec n × Vec n}
    (hf : ContDiff ℝ 2 fun y => f (p.1, y)) (hg : ContDiff ℝ 2 fun y => g (p.1, y)) :
    ornsteinUhlenbeck (fun q => f q + g q) p = ornsteinUhlenbeck f p + ornsteinUhlenbeck g p := by
  have hΔ : Δ (fun y => f (p.1, y) + g (p.1, y)) p.2 =
      Δ (fun y => f (p.1, y)) p.2 + Δ (fun y => g (p.1, y)) p.2 :=
    hf.contDiffAt.laplacian_add hg.contDiffAt
  have hD : fderiv ℝ (fun y => f (p.1, y) + g (p.1, y)) p.2 =
      fderiv ℝ (fun y => f (p.1, y)) p.2 + fderiv ℝ (fun y => g (p.1, y)) p.2 :=
    fderiv_fun_add (hf.differentiable (by norm_num) p.2) (hg.differentiable (by norm_num) p.2)
  simp only [ornsteinUhlenbeck]
  rw [hΔ, inner_gradient_right, inner_gradient_right, inner_gradient_right, hD]
  simp only [add_apply, conj_trivial]
  ring

/-- `L` commutes with multiplication by a function of `x`, on functions with `C²` velocity
fibers. -/
private theorem ornsteinUhlenbeck_mul_fst {f : Vec n × Vec n → ℝ} {c : Vec n → ℝ}
    {p : Vec n × Vec n} (hf : ContDiff ℝ 2 fun y => f (p.1, y)) :
    ornsteinUhlenbeck (fun q => f q * c q.1) p = ornsteinUhlenbeck f p * c p.1 := by
  have hfun : (fun y => f (p.1, y) * c p.1) = c p.1 • fun y => f (p.1, y) := by
    funext y
    exact mul_comm _ _
  have hΔ : Δ (fun y => f (p.1, y) * c p.1) p.2 = Δ (fun y => f (p.1, y)) p.2 * c p.1 := by
    rw [hfun, InnerProductSpace.laplacian_smul _ hf.contDiffAt, smul_eq_mul, mul_comm]
  have hD := fderiv_mul_const (hf.differentiable (by norm_num) p.2) (c p.1)
  simp only [ornsteinUhlenbeck]
  rw [hΔ, inner_gradient_right, inner_gradient_right, hD]
  simp only [smul_apply, smul_eq_mul, conj_trivial]
  ring

/-- `L` commutes with finite sums of functions with `C²` velocity fibers. -/
private theorem ornsteinUhlenbeck_sum {ι : Type*} (s : Finset ι) {f : ι → Vec n × Vec n → ℝ}
    {p : Vec n × Vec n} (hf : ∀ k ∈ s, ContDiff ℝ 2 fun y => f k (p.1, y)) :
    ornsteinUhlenbeck (fun q => ∑ k ∈ s, f k q) p = ∑ k ∈ s, ornsteinUhlenbeck (f k) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ornsteinUhlenbeck]
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, ContDiff ℝ 2 fun y => f j (p.1, y) :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hk]
    rw [ornsteinUhlenbeck_add, ih hs]
    · exact hf k (Finset.mem_insert_self k s)
    · exact ContDiff.sum hs

/-! ## `L` on the two terms of the corrector -/

/-- The coordinate `y ↦ yᵢ` is of class `C²`. -/
private theorem contDiff_coord (i : Fin n) : ContDiff ℝ 2 fun y : Vec n => y i := by
  fun_prop

/-- The Hermite polynomial `y ↦ yᵢyⱼ − δᵢⱼ` is of class `C²`. -/
private theorem contDiff_hermiteQuadratic (i j : Fin n) :
    ContDiff ℝ 2 fun y : Vec n => hermiteQuadratic y i j := by
  unfold hermiteQuadratic
  exact ((contDiff_coord i).mul (contDiff_coord j)).sub contDiff_const

/-- The first-degree term: `L(y·w(x)) = −y·w(x)`, by `eq:hermite-1` (`L yᵢ = −yᵢ`). -/
private theorem ornsteinUhlenbeck_inner_snd (w : Vec n → Vec n) (p : Vec n × Vec n) :
    ornsteinUhlenbeck (fun q => ⟪q.2, w q.1⟫) p = -⟪p.2, w p.1⟫ := by
  have e (y v : Vec n) : ⟪y, v⟫ = ∑ l, y l * v l := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [show (fun q : Vec n × Vec n => ⟪q.2, w q.1⟫) = fun q => ∑ l, q.2 l * w q.1 l from
    funext fun q => e q.2 (w q.1), ornsteinUhlenbeck_sum, e, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [ornsteinUhlenbeck_mul_fst (c := fun x => w x l) (contDiff_coord l),
      ornsteinUhlenbeck_coord, neg_mul]
  · exact fun l _ => (contDiff_coord l).mul (contDiff_const (c := w p.1 l))

/-- The second-degree term: `L((y⊗y − Id) : A(x)) = −2 (y⊗y − Id) : A(x)`, by `eq:hermite-2`
(`L(yᵢyⱼ − δᵢⱼ) = −2(yᵢyⱼ − δᵢⱼ)`). -/
private theorem ornsteinUhlenbeck_sum_hermiteQuadratic (A : Vec n → Fin n → Fin n → ℝ)
    (p : Vec n × Vec n) :
    ornsteinUhlenbeck (fun q => ∑ i, ∑ j, hermiteQuadratic q.2 i j * A q.1 i j) p =
      -2 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * A p.1 i j := by
  rw [ornsteinUhlenbeck_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ornsteinUhlenbeck_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ornsteinUhlenbeck_mul_fst (c := fun x => A x i j) (contDiff_hermiteQuadratic i j),
        ornsteinUhlenbeck_hermiteQuadratic, mul_assoc]
    · exact fun j _ => (contDiff_hermiteQuadratic i j).mul (contDiff_const (c := A p.1 i j))
  · exact fun i _ => ContDiff.sum fun j _ =>
      (contDiff_hermiteQuadratic i j).mul (contDiff_const (c := A p.1 i j))

/-- `L` on a corrector-shaped function `−y·w(x) − ½ α(x) (y⊗y − Id) : A(x)`, for an arbitrary
vector field `w`, coefficient `α` and matrix field `A`. -/
private theorem ornsteinUhlenbeck_corrector (w : Vec n → Vec n) (α : Vec n → ℝ)
    (A : Vec n → Fin n → Fin n → ℝ) (p : Vec n × Vec n) :
    ornsteinUhlenbeck (fun q => -⟪q.2, w q.1⟫
        - (1 / 2) * α q.1 * ∑ i, ∑ j, hermiteQuadratic q.2 i j * A q.1 i j) p =
      ⟪p.2, w p.1⟫ + α p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * A p.1 i j := by
  have e : (fun q : Vec n × Vec n => -⟪q.2, w q.1⟫
        - (1 / 2) * α q.1 * ∑ i, ∑ j, hermiteQuadratic q.2 i j * A q.1 i j) =
      fun q => ⟪q.2, w q.1⟫ * (-1 : ℝ)
        + (∑ i, ∑ j, hermiteQuadratic q.2 i j * A q.1 i j) * (-(1 / 2) * α q.1) := by
    funext q
    ring
  have h₁ : ContDiff ℝ 2 fun y : Vec n => ⟪y, w p.1⟫ := ContDiff.inner ℝ contDiff_id contDiff_const
  have h₂ : ContDiff ℝ 2 fun y : Vec n => ∑ i, ∑ j, hermiteQuadratic y i j * A p.1 i j :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_hermiteQuadratic i j).mul contDiff_const
  rw [e, ornsteinUhlenbeck_add (h₁.mul (contDiff_const (c := (-1 : ℝ))))
      (h₂.mul (contDiff_const (c := -(1 / 2) * α p.1))),
    ornsteinUhlenbeck_mul_fst (c := fun _ => (-1 : ℝ)) h₁,
    ornsteinUhlenbeck_mul_fst (c := fun x => -(1 / 2) * α x) h₂, ornsteinUhlenbeck_inner_snd,
    ornsteinUhlenbeck_sum_hermiteQuadratic]
  ring

/-! ## The cell problem -/

/-- **The Ornstein–Uhlenbeck operator on the kinetic corrector** (graph node
`eq:corrector-cell-problem`; `main-ndim-projection.tex` l.1332–1342, with the corrector of
`eq:intro-corrector`, l.334–342): `L g[a] = y·(∇ₓa + c a) + a (y⊗y − Id) : S`, where `S` is the
strain-rate tensor. At fixed `x`, `g[a]` is a polynomial of degree two in `y`, and the Hermite
identities `eq:hermite-1` and `eq:hermite-2` give `L` on each term. The identity holds for
arbitrary `b`, `a` and gradient field `Da`. -/
theorem ornsteinUhlenbeck_kineticCorrector (b : Vec n → Vec n) (a : Vec n → ℝ)
    (Da : Vec n → Vec n) (p : Vec n × Vec n) :
    ornsteinUhlenbeck (kineticCorrector b a Da) p =
      ⟪p.2, Da p.1 + a p.1 • acceleration b p.1⟫
        + a p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j :=
  ornsteinUhlenbeck_corrector (fun x => Da x + a x • acceleration b x) a (strainRate b) p

/-- **The corrector cell problem `L g[a] = (I − Π)𝒯a`** (graph node `eq:corrector-cell-problem`;
`main-ndim-projection.tex` l.1312–1317, proof l.1323–1348): for an incompressible `C¹` drift `b`
and a `C¹` spatial density `a`, the kinetic corrector `g[a]` with `Da = ∇ₓa` satisfies
`L g[a] = 𝒯a − Π𝒯a`. The second half of the cell problem, `Π g[a] = 0`, is
`maxwellianProjection_kineticCorrector`. -/
theorem ornsteinUhlenbeck_kineticCorrector_eq_sub {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    (hb_div : ∀ x, divergence b x = 0) {a : Vec n → ℝ} (ha : ContDiff ℝ 1 a)
    (p : Vec n × Vec n) :
    ornsteinUhlenbeck (kineticCorrector b a (∇ a)) p =
      transportOperator b (fun q => a q.1) p
        - maxwellianProjection (transportOperator b (fun q => a q.1)) p.1 := by
  have hg : kineticCorrector b a (∇ a) = fun q => -⟪q.2, ∇ a q.1 + a q.1 • acceleration b q.1⟫
      - (1 / 2) * a q.1 * ∑ i, ∑ j, hermiteQuadratic q.2 i j * jacobianEntry b q.1 i j :=
    funext (kineticCorrector_eq_jacobian b a (∇ a))
  rw [hg, ornsteinUhlenbeck_corrector (fun x => ∇ a x + a x • acceleration b x) a
    (jacobianEntry b), transportOperator_fun_fst hb hb_div ha,
    maxwellianProjection_transportOperator_fun_fst hb hb_div ha]
  ring

end StationaryKFP
