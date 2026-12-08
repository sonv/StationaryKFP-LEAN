/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Commutator
public import StationaryKFP.Approximation.TransportOperator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Torus.Bounded

/-!
# Differentiating the stationary error equation in the position

Step 1 of the proof of `lem:smooth-microscopic-x-regularity` in `main-ndim-projection.tex`
(commit `1f1676f`, graph node `lem:smooth-microscopic-x-regularity#differentiate`, l.2521–2543):
the position derivative `h_k = ∂_{x_k} h` of a solution of the first equation
`𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` (l.2097–2108) solves the differentiated
equation `eq:x-differentiated-stationary-error`, with the commutator
`[∂_k, 𝒯]h = (∂_k b)·∇_x h − (∂_k 𝓑)·∇_y h + (∂_k W) h` of `eq:x-transport-commutator-expanded`.

- `memSM_positionPartial`: the class `𝒮_M` of `def:SM` (l.1590–1597) is stable under `∂_{x_k}`,
  the routine claim of l.2135–2136 that `h_k ∈ 𝒮_M`;
- `positionPartial_ornsteinUhlenbeck`: `∂_k L f = L ∂_k f`, since `L = Δ_y − y·∇_y`
  (l.1082–1086) is independent of `x` (l.2523–2524);
- `positionPartial_transportOperator`: `∂_k 𝒯f = 𝒯 ∂_k f + [∂_k, 𝒯]f`, computed from the
  decomposition `𝒯f = (b + y)·∇_x f − 𝓑·∇_y f + Wf` of `eq:T-decomposition` (l.1130–1137), with
  `𝓑` and `W` from `eq:B-W-def` (l.1120–1124);
- `transportOperator_positionPartial_sub_ornsteinUhlenbeck`: the differentiated equation
  `eq:x-differentiated-stationary-error` (l.2525–2532).

All derivatives are expressed through the Fréchet derivatives of `f` on `ℝⁿ × ℝⁿ`: the partial
derivative of `f(x, y)` in `x` at fixed `y` along `v` is `Df(x, y)(v, 0)`, and the one in `y` at
fixed `x` is `Df(x, y)(0, v)`. Exchanging `∂_{x_k}` with `Δ_y`, `∇_y` and `∇_x` is the symmetry of
the second and third derivatives of the smooth function `f`, the classical facts invoked at
l.2135–2136. The differentiated equation needs no hypothesis on `R`: by the equation,
`−εR = 𝒯h − ε⁻¹ Lh` is smooth, and `∂_k(−εR) = −ε ∂_k R` holds for every function `R`.
-/

public section

open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Partial derivatives through the Fréchet derivative -/

/-- The derivative of `x' ↦ F(x', y)` is the derivative of `F` in the `x`-directions. -/
private theorem hasFDerivAt_fiber_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {x y : Vec n} (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun x' => F (x', y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

/-- The derivative of `y' ↦ F(x, y')` is the derivative of `F` in the `y`-directions. -/
private theorem hasFDerivAt_fiber_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {x y : Vec n} (hF : DifferentiableAt ℝ F (x, y)) :
    HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
  hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

/-- `∂_v F(·, y)(x) = DF(x, y)(v, 0)`. -/
private theorem fderiv_fiber_fst_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {x y : Vec n} (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun x' => F (x', y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  rw [(hasFDerivAt_fiber_fst hF).fderiv]
  rfl

/-- `∂_v F(x, ·)(y) = DF(x, y)(0, v)`. -/
private theorem fderiv_fiber_snd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec n × Vec n → E} {x y : Vec n} (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun y' => F (x, y')) y v = fderiv ℝ F (x, y) (0, v) := by
  rw [(hasFDerivAt_fiber_snd hF).fderiv]
  rfl

/-- `v·∇_x F(x, y) = DF(x, y)(v, 0)`. -/
private theorem inner_gradient_fiber_fst {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    ⟪v, ∇ (fun x' => F (x', y)) x⟫ = fderiv ℝ F (x, y) (v, 0) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fiber_fst_apply hF]

/-- `v·∇_y F(x, y) = DF(x, y)(0, v)`. -/
private theorem inner_gradient_fiber_snd {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    ⟪v, ∇ (fun y' => F (x, y')) y⟫ = fderiv ℝ F (x, y) (0, v) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fiber_snd_apply hF]

/-- `∂_k F = DF(e_k, 0)`. -/
private theorem positionPartial_eq_fderiv {F : Vec n × Vec n → ℝ} {p : Vec n × Vec n}
    (hF : DifferentiableAt ℝ F p) (k : Fin n) :
    positionPartial k F p = fderiv ℝ F p (EuclideanSpace.single k 1, 0) :=
  fderiv_fiber_fst_apply hF _

private theorem positionPartial_eq_fun {F : Vec n × Vec n → ℝ} (hF : Differentiable ℝ F)
    (k : Fin n) :
    positionPartial k F = fun p => fderiv ℝ F p (EuclideanSpace.single k 1, 0) :=
  funext fun p => positionPartial_eq_fderiv (hF p) k

/-- `∂_u (A(·) c) = (∂_u A) c` for a differentiable family `A` of continuous linear maps. -/
private theorem fderiv_apply_const_eq {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : E → G →L[ℝ] H} {q : E} (hA : DifferentiableAt ℝ A q) (c : G) (u : E) :
    fderiv ℝ (fun q' => A q' c) q u = fderiv ℝ A q u c := by
  rw [fderiv_clm_apply hA (differentiableAt_const c)]
  simp

/-- `∂_u (B(·) c d) = (∂_u B) c d` for a differentiable family `B` of bilinear maps. -/
private theorem fderiv_apply_apply_const_eq {E G H K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K] {B : E → G →L[ℝ] H →L[ℝ] K}
    {q : E} (hB : DifferentiableAt ℝ B q) (c : G) (d : H) (u : E) :
    fderiv ℝ (fun q' => B q' c d) q u = fderiv ℝ B q u c d := by
  rw [fderiv_apply_const_eq (hB.clm_apply (differentiableAt_const c)) d u,
    fderiv_apply_const_eq hB c u]

/-! ## Derivatives of a smooth function on `ℝⁿ × ℝⁿ` -/

private theorem contDiff_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2

/-- The second derivative of `f(x, ·)` is the second derivative of `f` in the `y`-directions. -/
private theorem fderiv_fderiv_fiber_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (x y u v : Vec n) :
    fderiv ℝ (fderiv ℝ fun y' => f (x, y')) y u v =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, u) (0, v) := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hg : ContDiff ℝ 2 fun y' => f (x, y') := hf.comp (contDiff_const.prodMk contDiff_id)
  have hDg : Differentiable ℝ (fderiv ℝ fun y' => f (x, y')) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h : (fun y' => fderiv ℝ (fun y'' => f (x, y'')) y' v) =
      fun y' => fderiv ℝ f (x, y') (0, v) :=
    funext fun y' => fderiv_fiber_snd_apply (hf1 _) v
  rw [← fderiv_apply_const_eq (hDg y) v u, h,
    fderiv_fiber_snd_apply (F := fun q => fderiv ℝ f q (0, v))
      ((hDf _).clm_apply (differentiableAt_const _)) u,
    fderiv_apply_const_eq (hDf _) _ _]

/-- `Δ_y f(x, y) = Σᵢ D²f(x, y)((0, eᵢ), (0, eᵢ))`. -/
private theorem laplacian_fiber_snd {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : Vec n) :
    Δ (fun y' => f (x, y')) y = ∑ i, fderiv ℝ (fderiv ℝ f) (x, y)
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_fderiv_fiber_snd hf]
  simp

/-- `Lf = Σᵢ D²f((0, eᵢ), (0, eᵢ)) − Df(0, y)`. -/
private theorem ornsteinUhlenbeck_eq_sum {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (p : Vec n × Vec n) :
    ornsteinUhlenbeck f p = ∑ i, fderiv ℝ (fderiv ℝ f) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
      - fderiv ℝ f p (0, p.2) := by
  rw [ornsteinUhlenbeck, laplacian_fiber_snd hf,
    inner_gradient_fiber_snd (hf.differentiable two_ne_zero _)]

/-- `𝒯f = Df(b + y, −𝓑) + Wf`, the decomposition `eq:T-decomposition` in terms of `Df`. -/
private theorem transportOperator_eq_fderiv {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (p : Vec n × Vec n) :
    transportOperator b f p =
      fderiv ℝ f p (b p.1 + p.2, -transportCoeff b p) + transportWeight b p * f p := by
  have hd : DifferentiableAt ℝ f p := hf.differentiable one_ne_zero p
  have hv : ((b p.1 + p.2, -transportCoeff b p) : Vec n × Vec n) =
      (b p.1 + p.2, 0) - (0, transportCoeff b p) := by
    ext <;> simp
  rw [transportOperator_eq_decomposition hb hf p, inner_gradient_fiber_fst hd,
    inner_gradient_fiber_snd hd, hv, map_sub]

private theorem contDiff_transportCoeff {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (transportCoeff b) :=
  ((contDiff_fderiv hb).comp contDiff_fst).clm_apply ((hb.comp contDiff_fst).add contDiff_snd)

private theorem contDiff_transportWeight {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (transportWeight b) :=
  ContDiff.inner ℝ contDiff_snd (contDiff_transportCoeff hb)

private theorem contDiff_transportOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (transportOperator b f) := by
  rw [show transportOperator b f = fun p =>
      fderiv ℝ f p (b p.1 + p.2, -transportCoeff b p) + transportWeight b p * f p from
    funext (transportOperator_eq_fderiv (hb.of_le (by simp)) (hf.of_le (by simp)))]
  exact ((contDiff_fderiv hf).clm_apply (((hb.comp contDiff_fst).add contDiff_snd).prodMk
    (contDiff_transportCoeff hb).neg)).add ((contDiff_transportWeight hb).mul hf)

private theorem contDiff_ornsteinUhlenbeck {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ornsteinUhlenbeck f) := by
  rw [show ornsteinUhlenbeck f = fun p => ∑ i, fderiv ℝ (fderiv ℝ f) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
      - fderiv ℝ f p (0, p.2) from funext (ornsteinUhlenbeck_eq_sum (hf.of_le (by simp)))]
  exact (ContDiff.sum fun i _ => ((contDiff_fderiv (contDiff_fderiv hf)).clm_apply
    contDiff_const).clm_apply contDiff_const).sub
      ((contDiff_fderiv hf).clm_apply (contDiff_const.prodMk contDiff_snd))

/-- The second derivative of a smooth function is symmetric. -/
private theorem fderiv_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p a b : E) :
    fderiv ℝ (fderiv ℝ f) p a b = fderiv ℝ (fderiv ℝ f) p b a :=
  hf.contDiffAt.isSymmSndFDerivAt (by simp) a b

/-- The third derivative of a smooth function is symmetric in its first two arguments. -/
private theorem fderiv_fderiv_fderiv_comm_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p b a c := by
  rw [(contDiff_fderiv hf).contDiffAt.isSymmSndFDerivAt (by simp) a b]

/-- The third derivative of a smooth function is symmetric in its last two arguments. -/
private theorem fderiv_fderiv_fderiv_comm_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p a c b := by
  have hd : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    (contDiff_fderiv (contDiff_fderiv hf)).differentiable (by simp)
  have h : (fun q => fderiv ℝ (fderiv ℝ f) q b c) = fun q => fderiv ℝ (fderiv ℝ f) q c b :=
    funext fun q => fderiv_fderiv_comm hf q b c
  rw [← fderiv_apply_apply_const_eq (hd p) b c a, h, fderiv_apply_apply_const_eq (hd p) c b a]

/-! ## The position derivative of the equation -/

/-- **`𝒮_M` is stable under position derivatives** (graph node
`lem:smooth-microscopic-x-regularity#differentiate`; the routine claim `h_k ∈ 𝒮_M` of
l.2135–2136 of `main-ndim-projection.tex`, with `𝒮_M` from `def:SM`, l.1590–1597): if
`f ∈ 𝒮_M`, then `∂_{x_k} f ∈ 𝒮_M`. -/
theorem memSM_positionPartial {f : Vec n × Vec n → ℝ} (hf : MemSM f) (k : Fin n) :
    MemSM (positionPartial k f) := by
  obtain ⟨hs, hper, hL⟩ := hf
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := contDiff_fderiv hs
  have hk : positionPartial k f = fun p => fderiv ℝ f p (EuclideanSpace.single k 1, 0) :=
    positionPartial_eq_fun (hs.differentiable (by simp)) k
  have hks : ContDiff ℝ ∞ fun p => fderiv ℝ f p (EuclideanSpace.single k 1, 0) :=
    hD.clm_apply contDiff_const
  refine ⟨hk ▸ hks, fun z x v => ?_, fun N j => ?_⟩
  · have hper' : IsPeriodic fun x' => f (x', v) := fun z x => hper z x v
    exact congrArg (fun L => L (EuclideanSpace.single k 1)) (hper'.isPeriodic_fderiv z x)
  · rw [hk]
    refine (hL N (j + 1)).of_le ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((continuous_const.add (continuous_norm.comp continuous_snd)).pow N).mul
        (hks.continuous_iteratedFDeriv (mod_cast le_top)).norm).aestronglyMeasurable
    · have hw : ‖((EuclideanSpace.single k 1, 0) : Vec n × Vec n)‖ = 1 := by simp
      have h := norm_iteratedFDeriv_clm_apply_const
        (c := ((EuclideanSpace.single k 1, 0) : Vec n × Vec n)) (x := p) (n := j)
        hD.contDiffAt (mod_cast le_top)
      rw [hw, one_mul, norm_iteratedFDeriv_fderiv] at h
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **`L` commutes with `∂_{x_k}`** (graph node
`lem:smooth-microscopic-x-regularity#differentiate`; l.2523–2524 of `main-ndim-projection.tex`,
"Since `L` is independent of `x`", with `L = Δ_y − y·∇_y` from l.1082–1086): for smooth `f`,
`∂_k(Lf) = L(∂_k f)`. -/
theorem positionPartial_ornsteinUhlenbeck {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : Fin n) (p : Vec n × Vec n) :
    positionPartial k (ornsteinUhlenbeck f) p = ornsteinUhlenbeck (positionPartial k f) p := by
  set w : Vec n × Vec n := (EuclideanSpace.single k 1, 0) with hw
  set u : Fin n → Vec n × Vec n := fun i => (0, EuclideanSpace.single i 1)
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := contDiff_fderiv hf
  have hd1 : Differentiable ℝ (fderiv ℝ f) := hD.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    (contDiff_fderiv hD).differentiable (by simp)
  have hFs : ContDiff ℝ ∞ fun q => fderiv ℝ f q w := hD.clm_apply contDiff_const
  have hFd : Differentiable ℝ (fderiv ℝ fun q => fderiv ℝ f q w) :=
    (contDiff_fderiv hFs).differentiable (by simp)
  -- The derivatives of `∂_k f = Df(e_k, 0)`.
  have hF1 : ∀ q v, fderiv ℝ (fun q => fderiv ℝ f q w) q v = fderiv ℝ (fderiv ℝ f) q v w :=
    fun q v => fderiv_apply_const_eq (hd1 q) w v
  have hF2 : ∀ a c, fderiv ℝ (fderiv ℝ fun q => fderiv ℝ f q w) p a c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p a c w := by
    intro a c
    have h : (fun q => fderiv ℝ (fun q => fderiv ℝ f q w) q c) =
        fun q => fderiv ℝ (fderiv ℝ f) q c w := funext fun q => hF1 q c
    rw [← fderiv_apply_const_eq (hFd p) c a, h, fderiv_apply_apply_const_eq (hd2 p) c w a]
  -- The derivative of `Lf` along `(e_k, 0)`.
  have hpair : HasFDerivAt (fun q : Vec n × Vec n => ((0 : Vec n), q.2))
      ((0 : Vec n × Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))) p :=
    (hasFDerivAt_const 0 p).prodMk hasFDerivAt_snd
  have hA : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
      (fun q => fderiv ℝ (fderiv ℝ f) q (u i) (u i)) p := fun i _ =>
    ((hd2 p).clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hB : DifferentiableAt ℝ (fun q : Vec n × Vec n => fderiv ℝ f q (0, q.2)) p :=
    (hd1 p).clm_apply hpair.differentiableAt
  have hL : ornsteinUhlenbeck f =
      fun q => ∑ i, fderiv ℝ (fderiv ℝ f) q (u i) (u i) - fderiv ℝ f q (0, q.2) :=
    funext (ornsteinUhlenbeck_eq_sum (hf.of_le (by simp)))
  have hLHS : positionPartial k (ornsteinUhlenbeck f) p =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p w (u i) (u i)
        - fderiv ℝ (fderiv ℝ f) p w (0, p.2) := by
    rw [positionPartial_eq_fderiv ((contDiff_ornsteinUhlenbeck hf).differentiable (by simp) p) k,
      ← hw, hL, fderiv_fun_sub (DifferentiableAt.fun_sum hA) hB, fderiv_fun_sum hA,
      fderiv_clm_apply (hd1 p) hpair.differentiableAt, hpair.fderiv]
    simp [hw, fderiv_apply_apply_const_eq (hd2 p), Prod.mk_zero_zero]
  rw [hLHS, positionPartial_eq_fun (hf.differentiable (by simp)) k, ← hw,
    ornsteinUhlenbeck_eq_sum (hFs.of_le (by simp)) p, hF1]
  simp only [hF2]
  congr 1
  · exact Finset.sum_congr rfl fun i _ =>
      (fderiv_fderiv_fderiv_comm_left hf p _ _ _).trans
        (fderiv_fderiv_fderiv_comm_right hf p _ _ _)
  · exact fderiv_fderiv_comm hf p _ _

/-- **The commutator `[∂_k, 𝒯]`** (graph node `lem:smooth-microscopic-x-regularity#differentiate`;
`eq:x-transport-commutator-expanded`, l.2533–2543 of `main-ndim-projection.tex`, computed from
`eq:T-decomposition`, l.1130–1137): for smooth `b` and `f`, `∂_k(𝒯f) = 𝒯(∂_k f) + [∂_k, 𝒯]f`
with `[∂_k, 𝒯]f = (∂_k b)·∇_x f − (∂_k 𝓑)·∇_y f + (∂_k W) f`. -/
theorem positionPartial_transportOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin n) (p : Vec n × Vec n) :
    positionPartial k (transportOperator b f) p =
      transportOperator b (positionPartial k f) p + transportCommutator b k f p := by
  obtain ⟨x, y⟩ := p
  set w : Vec n × Vec n := (EuclideanSpace.single k 1, 0) with hw
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := contDiff_fderiv hf
  have hd0 : Differentiable ℝ f := hf.differentiable (by simp)
  have hd1 : Differentiable ℝ (fderiv ℝ f) := hD.differentiable (by simp)
  have hbd : Differentiable ℝ b := hb.differentiable (by simp)
  have hBd : Differentiable ℝ (transportCoeff b) :=
    (contDiff_transportCoeff hb).differentiable (by simp)
  have hWd : Differentiable ℝ (transportWeight b) :=
    (contDiff_transportWeight hb).differentiable (by simp)
  have hFs : ContDiff ℝ ∞ fun q => fderiv ℝ f q w := hD.clm_apply contDiff_const
  have hV : HasFDerivAt (fun q : Vec n × Vec n => (b q.1 + q.2, -transportCoeff b q))
      (((fderiv ℝ b x).comp (ContinuousLinearMap.fst ℝ (Vec n) (Vec n))
        + ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).prod (-fderiv ℝ (transportCoeff b) (x, y)))
      (x, y) :=
    (((hbd x).hasFDerivAt.comp (x, y) hasFDerivAt_fst).add hasFDerivAt_snd).prodMk
      (hBd (x, y)).hasFDerivAt.neg
  have hT : transportOperator b f = fun q =>
      fderiv ℝ f q (b q.1 + q.2, -transportCoeff b q) + transportWeight b q * f q :=
    funext (transportOperator_eq_fderiv (hb.of_le (by simp)) (hf.of_le (by simp)))
  have hsplit : ∀ a c : Vec n,
      fderiv ℝ f (x, y) (a, -c) = fderiv ℝ f (x, y) (a, 0) - fderiv ℝ f (x, y) (0, c) :=
    fun a c => by
      rw [← map_sub]
      congr 1
      ext <;> simp
  have hLHS : positionPartial k (transportOperator b f) (x, y) =
      fderiv ℝ f (x, y) (fderiv ℝ b x (EuclideanSpace.single k 1), -fderiv ℝ (transportCoeff b)
        (x, y) w) + fderiv ℝ (fderiv ℝ f) (x, y) w (b x + y, -transportCoeff b (x, y))
        + (transportWeight b (x, y) * fderiv ℝ f (x, y) w
          + f (x, y) * fderiv ℝ (transportWeight b) (x, y) w) := by
    rw [positionPartial_eq_fderiv ((contDiff_transportOperator hb hf).differentiable (by simp) _)
      k, ← hw, hT,
      fderiv_fun_add ((hd1 _).clm_apply hV.differentiableAt) ((hWd _).fun_mul (hd0 _)),
      fderiv_clm_apply (hd1 _) hV.differentiableAt, hV.fderiv, fderiv_fun_mul (hWd _) (hd0 _)]
    simp [hw]
  rw [hLHS, positionPartial_eq_fun hd0 k, ← hw,
    transportOperator_eq_fderiv (hb.of_le (by simp)) (hFs.of_le (by simp)),
    fderiv_apply_const_eq (hd1 _), transportCommutator, inner_gradient_fiber_fst (hd0 _),
    inner_gradient_fiber_snd (hd0 _), fderiv_fiber_fst_apply (hBd _),
    fderiv_fiber_fst_apply (hWd _), ← hw, hsplit, fderiv_fderiv_comm hf _ w]
  ring

/-- **The differentiated stationary error equation** `eq:x-differentiated-stationary-error`
(graph node `lem:smooth-microscopic-x-regularity#differentiate`, l.2525–2532 of
`main-ndim-projection.tex`): if `𝒯h − ε⁻¹ Lh = −εR`, the first equation of
`eq:stationary-pair-hypotheses` (l.2101–2108), then `h_k = ∂_{x_k} h` solves
`𝒯h_k − ε⁻¹ Lh_k = −ε ∂_k R − [∂_k, 𝒯]h`. No hypothesis on `R` is needed: by the equation,
`−εR = 𝒯h − ε⁻¹ Lh` is smooth, and `∂_k(−εR) = −ε ∂_k R` holds for every function `R`. -/
theorem transportOperator_positionPartial_sub_ornsteinUhlenbeck {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} {h R : Vec n × Vec n → ℝ} (hh : ContDiff ℝ ∞ h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (k : Fin n) (p : Vec n × Vec n) :
    transportOperator b (positionPartial k h) p
        - ε⁻¹ * ornsteinUhlenbeck (positionPartial k h) p =
      -ε * positionPartial k R p - transportCommutator b k h p := by
  have hTd : Differentiable ℝ (transportOperator b h) :=
    (contDiff_transportOperator hb hh).differentiable (by simp)
  have hLd : Differentiable ℝ (ornsteinUhlenbeck h) :=
    (contDiff_ornsteinUhlenbeck hh).differentiable (by simp)
  have hR : -ε * positionPartial k R p = positionPartial k (transportOperator b h) p
      - ε⁻¹ * positionPartial k (ornsteinUhlenbeck h) p := by
    have h₁ : -ε * positionPartial k R p = positionPartial k (fun q => -ε * R q) p := by
      simp only [positionPartial]
      rw [show (fun x' => -ε * R (x', p.2)) = (-ε) • fun x' => R (x', p.2) from rfl,
        fderiv_const_smul_field]
      rfl
    rw [h₁, show (fun q => -ε * R q) = fun q =>
        transportOperator b h q - ε⁻¹ * ornsteinUhlenbeck h q from funext fun q => (heq q).symm,
      positionPartial_eq_fderiv ((hTd p).fun_sub ((hLd p).const_mul _)) k,
      positionPartial_eq_fderiv (hTd p) k, positionPartial_eq_fderiv (hLd p) k,
      fderiv_fun_sub (hTd p) ((hLd p).const_mul _), fderiv_const_mul (hLd p)]
    simp
  rw [hR, positionPartial_transportOperator hb hh k p, positionPartial_ornsteinUhlenbeck hh k p]
  ring

end StationaryKFP
