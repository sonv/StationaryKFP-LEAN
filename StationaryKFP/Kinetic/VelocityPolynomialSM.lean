/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.VelocityPolynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Kinetic.SMClosure
import StationaryKFP.Torus.Bounded

/-!
# Polynomials in the velocity and the class `𝒮_M`

The first part of graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual` (`main-ndim-projection.tex`,
commit `1f1676f`, proof of `lem:stationary-kinetic-smoothness`, l.1608–1611): the polynomials in
the centered velocity `y` with smooth `ℤⁿ`-periodic coefficients in `x` (`IsVelocityPolynomial`)
belong to the class `𝒮_M` of `def:SM` (l.1592–1597), and the transport operator `𝒯` maps them to
such polynomials.

- `MemSM.coord_mul` and `MemSM.fun_fst_mul`: `𝒮_M` is closed under multiplication by a velocity
  coordinate `y_k` and by a smooth periodic function `a(x)`. By the Leibniz rule
  `‖Dᵏ(g f)‖ ≤ ∑ᵢ C(k, i) ‖Dⁱ g‖ ‖D^{k−i} f‖` (`norm_iteratedFDeriv_mul_le`), it suffices that
  every derivative of `g` is bounded by a constant times `(1 + |y|)ᵐ`. For the linear function
  `g = y_k` (with `m = 1`), the derivatives of order `0`, `1` and `≥ 2` are bounded by `|y|`, `1`
  and `0`; for `g = a(x)` (with `m = 0`), they are bounded because they are periodic.
- `IsVelocityPolynomial.memSM`: a monomial `c(x) y^β` is obtained from `c(x) ∈ 𝒮_M`
  (`memSM_fun_fst`, where the finite Gaussian moments of `ext:gaussian-moments` enter,
  l.1610–1611) by multiplying by velocity coordinates, and `𝒮_M` is closed under finite sums
  (`MemSM.add`).
- `isVelocityPolynomial_transportOperator`: by `eq:T-decomposition` (l.1130–1137),
  `𝒯f = (b + y)·∇ₓf − 𝓑·∇_y f + W f` for a smooth `f`, and for a smooth periodic `b` the
  coefficients `b + y`, `𝓑 = (D_x b)(b + y)` and `W = y·𝓑` of `eq:B-W-def` (l.1120–1124) are
  polynomials in `y` with smooth periodic coefficients. The velocity polynomials are closed under
  sums and products, under `∂ₓ` (differentiate the coefficients) and under `∂_y`
  (`∂_{y_k} y^β = β_k y^{β − e_k}`).

These are the implicit edges `eq:T-decomposition` and `sec:approximation#transport-operator` of
the node (l.1608–1609). The results concern arbitrary velocity polynomials, not the stationary
density; `StationaryKFP.Kinetic.ProfileSmoothness`, the second part of the node, applies them to
the first-order profile and to the residual.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Products in `𝒮_M` -/

/-- The weighted derivative `(1 + |y|)ᴺ ‖Dᵏ f‖` of a smooth function is continuous. -/
private theorem continuous_weight_mul_norm_iteratedFDeriv {f : Vec n × Vec n → ℝ}
    (hf : ContDiff ℝ ∞ f) (N k : ℕ) :
    Continuous fun p : Vec n × Vec n => (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k f p‖ :=
  ((continuous_const.add (continuous_norm.comp continuous_snd)).pow N).mul
    (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm

/-- `𝒮_M` is closed under multiplication by a smooth function `g`, periodic in the position,
whose derivatives of every order grow at most like a fixed power `(1 + |y|)ᵐ`. -/
private theorem MemSM.mul_of_norm_iteratedFDeriv_le {f g : Vec n × Vec n → ℝ} (hf : MemSM f)
    (hg : ContDiff ℝ ∞ g) (hg_per : IsPeriodicInPosition g) (m : ℕ)
    (hbound : ∀ i : ℕ, ∃ C, 0 ≤ C ∧ ∀ p : Vec n × Vec n,
      ‖iteratedFDeriv ℝ i g p‖ ≤ C * (1 + ‖p.2‖) ^ m) :
    MemSM (fun p => g p * f p) := by
  obtain ⟨hfs, hfp, hfL⟩ := hf
  choose C hC0 hC using hbound
  have hs : ContDiff ℝ ∞ fun p => g p * f p := hg.mul hfs
  refine ⟨hs, fun z x v => by simp only [hg_per z x v, hfp z x v], fun N k => ?_⟩
  have hL : MemLp (fun p : Vec n × Vec n => ∑ i ∈ Finset.range (k + 1),
      ((k.choose i : ℝ) * C i) * ((1 + ‖p.2‖) ^ (N + m) * ‖iteratedFDeriv ℝ (k - i) f p‖))
      2 gaussianPhaseMeasure :=
    memLp_finsetSum _ fun i _ => (hfL (N + m) (k - i)).const_mul _
  refine hL.of_le (continuous_weight_mul_norm_iteratedFDeriv hs N k).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hw : 0 ≤ (1 + ‖p.2‖) ^ N := by positivity
  have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1),
      ((k.choose i : ℝ) * C i) * ((1 + ‖p.2‖) ^ (N + m) * ‖iteratedFDeriv ℝ (k - i) f p‖) :=
    Finset.sum_nonneg fun i _ => by have := hC0 i; positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hsum]
  calc (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun p => g p * f p) p‖
      ≤ (1 + ‖p.2‖) ^ N * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g p‖ * ‖iteratedFDeriv ℝ (k - i) f p‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hg hfs p (mod_cast le_top)) hw
    _ ≤ (1 + ‖p.2‖) ^ N * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (C i * (1 + ‖p.2‖) ^ m) * ‖iteratedFDeriv ℝ (k - i) f p‖ := by
        gcongr with i hi
        exact hC i p
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- The iterated derivatives of the velocity coordinate `(x, y) ↦ y_k` grow at most like
`1 + |y|`: the function itself is bounded by `|y|`, its derivative is a linear map of norm at most
`1`, and its higher derivatives vanish. -/
private theorem norm_iteratedFDeriv_coord_le (k : Fin n) (i : ℕ) (p : Vec n × Vec n) :
    ‖iteratedFDeriv ℝ i (fun q : Vec n × Vec n => q.2 k) p‖ ≤ 1 * (1 + ‖p.2‖) ^ 1 := by
  set L : Vec n × Vec n →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : Vec n →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))
  have hL : (fun q : Vec n × Vec n => q.2 k) = ⇑L := rfl
  have hLq : ∀ q : Vec n × Vec n, ‖L q‖ ≤ ‖q.2‖ := fun q => PiLp.norm_apply_le q.2 k
  have hLn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun q => by
    rw [one_mul]
    exact (hLq q).trans (norm_snd_le q)
  have hp : 0 ≤ ‖p.2‖ := norm_nonneg _
  rw [hL]
  rcases i with _ | _ | i
  · rw [norm_iteratedFDeriv_zero]
    linarith [hLq p]
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    linarith
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ ⇑L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- **`𝒮_M` is closed under multiplication by a velocity coordinate `y_k`** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1611 of
`main-ndim-projection.tex`; `def:SM`, l.1592–1597). -/
theorem MemSM.coord_mul {f : Vec n × Vec n → ℝ} (hf : MemSM f) (k : Fin n) :
    MemSM (fun p => p.2 k * f p) := by
  set L : Vec n × Vec n →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : Vec n →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (Vec n) (Vec n))
  have hL : (fun q : Vec n × Vec n => q.2 k) = ⇑L := rfl
  exact hf.mul_of_norm_iteratedFDeriv_le (g := fun q : Vec n × Vec n => q.2 k)
    (hL ▸ L.contDiff) (fun _ _ _ => rfl) 1
    fun i => ⟨1, zero_le_one, norm_iteratedFDeriv_coord_le k i⟩

/-- **`𝒮_M` is closed under multiplication by a smooth periodic function of the position**
(graph node `lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1611 of
`main-ndim-projection.tex`; `def:SM`, l.1592–1597). -/
theorem MemSM.fun_fst_mul {f : Vec n × Vec n → ℝ} (hf : MemSM f) {a : Vec n → ℝ}
    (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) : MemSM (fun p => a p.1 * f p) := by
  refine hf.mul_of_norm_iteratedFDeriv_le (g := fun p : Vec n × Vec n => a p.1)
    (ha.comp contDiff_fst) (fun z x _ => ha_per z x) 0 fun i => ?_
  obtain ⟨C, hC0, hC⟩ := ha_per.exists_norm_iteratedFDeriv_le ha i
  refine ⟨C, hC0, fun p => ?_⟩
  set L := ContinuousLinearMap.fst ℝ (Vec n) (Vec n)
  have hfun : (fun p : Vec n × Vec n => a p.1) = a ∘ L := rfl
  rw [hfun, L.iteratedFDeriv_comp_right ha p (mod_cast le_top), pow_zero, mul_one]
  calc _ ≤ ‖iteratedFDeriv ℝ i a (L p)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * 1 :=
        mul_le_mul (hC _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
          ContinuousLinearMap.norm_fst_le ℝ _ _) (by positivity) hC0
    _ = C := mul_one C

/-! ## Velocity polynomials belong to `𝒮_M` -/

/-- `𝒮_M` is closed under multiplication by a power `y_k^e` of a velocity coordinate. -/
private theorem MemSM.coord_pow_mul {f : Vec n × Vec n → ℝ} (hf : MemSM f) (k : Fin n)
    (e : ℕ) : MemSM (fun p => p.2 k ^ e * f p) := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using hf
  | succ e ih =>
      have heq : (fun p : Vec n × Vec n => p.2 k ^ (e + 1) * f p) =
          fun p => p.2 k * (p.2 k ^ e * f p) := funext fun p => by ring
      rw [heq]
      exact ih.coord_mul k

/-- A monomial `c(x) y^β` with a smooth periodic coefficient belongs to `𝒮_M`. -/
private theorem memSM_monomial {c : Vec n → ℝ} (hc : ContDiff ℝ ∞ c) (hc_per : IsPeriodic c)
    (β : Fin n → ℕ) : MemSM (fun p : Vec n × Vec n => c p.1 * ∏ i, p.2 i ^ β i) := by
  classical
  suffices h : ∀ s : Finset (Fin n),
      MemSM (fun p : Vec n × Vec n => c p.1 * ∏ i ∈ s, p.2 i ^ β i) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, mul_one] using memSM_fun_fst hc hc_per
  | insert i s hi ih =>
      have heq : (fun p : Vec n × Vec n => c p.1 * ∏ j ∈ insert i s, p.2 j ^ β j) =
          fun p => p.2 i ^ β i * (c p.1 * ∏ j ∈ s, p.2 j ^ β j) := funext fun p => by
        rw [Finset.prod_insert hi]
        ring
      rw [heq]
      exact ih.coord_pow_mul i (β i)

/-- `𝒮_M` is closed under finite sums. -/
private theorem memSM_finset_sum {ι : Type*} (s : Finset ι) {F : ι → Vec n × Vec n → ℝ}
    (hF : ∀ j ∈ s, MemSM (F j)) : MemSM (fun p => ∑ j ∈ s, F j p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        memSM_fun_fst (a := fun _ : Vec n => (0 : ℝ)) contDiff_const fun _ _ => rfl
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hF j (Finset.mem_insert_self j s)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- **A polynomial in the velocity with smooth periodic coefficients belongs to `𝒮_M`** (graph
node `lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1609–1611 of
`main-ndim-projection.tex`): its derivatives grow at most polynomially in `y`, and Gaussian
moments of all orders are finite. -/
theorem IsVelocityPolynomial.memSM {f : Vec n × Vec n → ℝ} (hf : IsVelocityPolynomial f) :
    MemSM f := by
  obtain ⟨m, c, β, hc, hf⟩ := hf
  rw [show f = fun p => ∑ j, c j p.1 * ∏ i, p.2 i ^ β j i from funext hf]
  exact memSM_finset_sum _ fun j _ => memSM_monomial (hc j).1 (hc j).2 (β j)

/-! ## Closure properties of the velocity polynomials -/

/-- A function equal to a velocity polynomial is a velocity polynomial. -/
private theorem IsVelocityPolynomial.of_eq {f g : Vec n × Vec n → ℝ}
    (hg : IsVelocityPolynomial g) (h : ∀ p, f p = g p) : IsVelocityPolynomial f := by
  obtain ⟨m, c, β, hc, hg⟩ := hg
  exact ⟨m, c, β, hc, fun p => (h p).trans (hg p)⟩

/-- A smooth periodic function of the position is a velocity polynomial. -/
private theorem isVelocityPolynomial_fun_fst {c : Vec n → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc_per : IsPeriodic c) : IsVelocityPolynomial (fun p : Vec n × Vec n => c p.1) :=
  ⟨1, fun _ => c, fun _ _ => 0, fun _ => ⟨hc, hc_per⟩, fun p => by simp⟩

/-- A velocity coordinate `y_k` is a velocity polynomial. -/
private theorem isVelocityPolynomial_coord (k : Fin n) :
    IsVelocityPolynomial (fun p : Vec n × Vec n => p.2 k) := by
  refine ⟨1, fun _ _ => 1, fun _ => Pi.single k 1, fun _ => ⟨contDiff_const, fun _ _ => rfl⟩,
    fun p => ?_⟩
  rw [Fin.sum_univ_one, one_mul, Fintype.prod_eq_single k fun i hi => by simp [hi]]
  simp

/-- The sum of two velocity polynomials is a velocity polynomial. -/
private theorem IsVelocityPolynomial.add {f g : Vec n × Vec n → ℝ} (hf : IsVelocityPolynomial f)
    (hg : IsVelocityPolynomial g) : IsVelocityPolynomial (fun p => f p + g p) := by
  obtain ⟨m, c, β, hc, hf⟩ := hf
  obtain ⟨m', c', β', hc', hg⟩ := hg
  have hcc : ∀ j, ContDiff ℝ ∞ (Fin.append c c' j) ∧ IsPeriodic (Fin.append c c' j) := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hc j
    | right j => simpa only [Fin.append_right] using hc' j
  refine ⟨m + m', Fin.append c c', Fin.append β β', hcc, fun p => ?_⟩
  dsimp only
  rw [Fin.sum_univ_add, hf p, hg p]
  simp only [Fin.append_left, Fin.append_right]

/-- The product of two velocity polynomials is a velocity polynomial. -/
private theorem IsVelocityPolynomial.mul {f g : Vec n × Vec n → ℝ} (hf : IsVelocityPolynomial f)
    (hg : IsVelocityPolynomial g) : IsVelocityPolynomial (fun p => f p * g p) := by
  obtain ⟨m, c, β, hc, hf⟩ := hf
  obtain ⟨m', c', β', hc', hg⟩ := hg
  refine ⟨m * m', fun q x => c (finProdFinEquiv.symm q).1 x * c' (finProdFinEquiv.symm q).2 x,
    fun q => β (finProdFinEquiv.symm q).1 + β' (finProdFinEquiv.symm q).2,
    fun q => ⟨(hc _).1.mul (hc' _).1, fun z x => by simp only [(hc _).2 z x, (hc' _).2 z x]⟩,
    fun p => ?_⟩
  dsimp only
  rw [hf p, hg p, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun jl => ?_
  simp only [Equiv.symm_apply_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- A finite sum of velocity polynomials is a velocity polynomial. -/
private theorem isVelocityPolynomial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → Vec n × Vec n → ℝ} (hF : ∀ j ∈ s, IsVelocityPolynomial (F j)) :
    IsVelocityPolynomial (fun p => ∑ j ∈ s, F j p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun p => by simp⟩
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hF j (Finset.mem_insert_self j s)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- A constant multiple of a velocity polynomial is a velocity polynomial. -/
private theorem IsVelocityPolynomial.const_mul {f : Vec n × Vec n → ℝ}
    (hf : IsVelocityPolynomial f) (r : ℝ) : IsVelocityPolynomial (fun p => r * f p) :=
  (isVelocityPolynomial_fun_fst (c := fun _ => r) contDiff_const fun _ _ => rfl).mul hf

/-- The difference of two velocity polynomials is a velocity polynomial. -/
private theorem IsVelocityPolynomial.sub {f g : Vec n × Vec n → ℝ} (hf : IsVelocityPolynomial f)
    (hg : IsVelocityPolynomial g) : IsVelocityPolynomial (fun p => f p - g p) :=
  (hf.add (hg.const_mul (-1))).of_eq fun p => by ring

/-- The derivative of a velocity polynomial in the position, along `v`, is a velocity
polynomial: differentiate the coefficients. -/
private theorem IsVelocityPolynomial.fderiv_fst {f : Vec n × Vec n → ℝ}
    (hf : IsVelocityPolynomial f) (v : Vec n) :
    IsVelocityPolynomial (fun p => fderiv ℝ (fun x' => f (x', p.2)) p.1 v) := by
  obtain ⟨m, c, β, hc, hf⟩ := hf
  refine ⟨m, fun j x => fderiv ℝ (c j) x v, β, fun j => ⟨?_, fun z x => ?_⟩, fun p => ?_⟩
  · exact (contDiff_infty_iff_fderiv.1 (hc j).1).2.clm_apply contDiff_const
  · simp only [isPeriodic_fderiv (hc j).2 z x]
  · have heq : (fun x' => f (x', p.2)) = fun x' => ∑ j, c j x' * ∏ i, p.2 i ^ β j i :=
      funext fun x' => hf (x', p.2)
    have hd : HasFDerivAt (fun x' => ∑ j, c j x' * ∏ i, p.2 i ^ β j i)
        (∑ j, (∏ i, p.2 i ^ β j i) • fderiv ℝ (c j) p.1) p.1 :=
      HasFDerivAt.fun_sum fun j _ =>
        (((hc j).1.differentiable (by simp)) p.1).hasFDerivAt.mul_const _
    dsimp only
    rw [heq, hd.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The derivative of the monomial `y^β = ∏ᵢ yᵢ^{βᵢ}`. -/
private theorem hasFDerivAt_monomial (β : Fin n → ℕ) (y : Vec n) :
    HasFDerivAt (fun y' : Vec n => ∏ i, y' i ^ β i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, y j ^ β j) •
        ((β i • y i ^ (β i - 1)) • (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ))) y :=
  HasFDerivAt.finsetProd fun i _ => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).hasFDerivAt.pow (β i)

/-- The derivative of the monomial `y^β` along `e_k` is `β_k y^{β − e_k}`, where `β − e_k`
lowers the `k`-th exponent by one (the factor `β_k` vanishes when that exponent is `0`). -/
private theorem fderiv_monomial_single (β : Fin n → ℕ) (y : Vec n) (k : Fin n) :
    fderiv ℝ (fun y' : Vec n => ∏ i, y' i ^ β i) y (EuclideanSpace.single k 1) =
      (β k : ℝ) * ∏ i, y i ^ Function.update β k (β k - 1) i := by
  have hprod : ∏ i ∈ Finset.univ.erase k, y i ^ Function.update β k (β k - 1) i =
      ∏ i ∈ Finset.univ.erase k, y i ^ β i :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [(hasFDerivAt_monomial β y).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, PiLp.proj_apply,
    PiLp.single_apply]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp),
    ← Finset.mul_prod_erase Finset.univ (fun i => y i ^ Function.update β k (β k - 1) i)
      (Finset.mem_univ k), Function.update_self, hprod]
  simp only [ite_true]
  ring

/-- The derivative of a velocity polynomial in the velocity, along `e_k`, is a velocity
polynomial: `∂_{y_k} y^β = β_k y^{β − e_k}`. -/
private theorem IsVelocityPolynomial.fderiv_snd {f : Vec n × Vec n → ℝ}
    (hf : IsVelocityPolynomial f) (k : Fin n) :
    IsVelocityPolynomial
      (fun p => fderiv ℝ (fun y' => f (p.1, y')) p.2 (EuclideanSpace.single k 1)) := by
  obtain ⟨m, c, β, hc, hf⟩ := hf
  refine ⟨m, fun j x => (β j k : ℝ) * c j x, fun j => Function.update (β j) k (β j k - 1),
    fun j => ⟨contDiff_const.mul (hc j).1, fun z x => by simp only [(hc j).2 z x]⟩,
    fun p => ?_⟩
  have heq : (fun y' => f (p.1, y')) = fun y' => ∑ j, c j p.1 * ∏ i, y' i ^ β j i :=
    funext fun y' => hf (p.1, y')
  have hd : HasFDerivAt (fun y' => ∑ j, c j p.1 * ∏ i, y' i ^ β j i)
      (∑ j, c j p.1 • fderiv ℝ (fun y' : Vec n => ∏ i, y' i ^ β j i) p.2) p.2 :=
    HasFDerivAt.fun_sum fun j _ =>
      (hasFDerivAt_monomial (β j) p.2).differentiableAt.hasFDerivAt.const_mul _
  dsimp only
  rw [heq, hd.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_monomial_single]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The transport operator preserves the velocity polynomials -/

/-- A linear map on `ℝⁿ` in coordinates: `T y = ∑ⱼ yⱼ T eⱼ`. -/
private theorem continuousLinearMap_apply_eq_sum (T : Vec n →L[ℝ] Vec n) (y : Vec n) :
    T y = ∑ j, y j • T (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
  simp [map_sum]

/-- **The transport operator maps velocity polynomials to velocity polynomials** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1609 of
`main-ndim-projection.tex`, with `eq:T-decomposition`, l.1130–1137, and `eq:B-W-def`,
l.1120–1124): for a smooth periodic `b`, if `f` is a polynomial in `y` with smooth periodic
coefficients, so is `𝒯f = (b + y)·∇ₓf − 𝓑·∇_y f + W f`, since `b + y`, `𝓑 = (D_x b)(b + y)` and
`W = y·𝓑` are such polynomials. -/
theorem isVelocityPolynomial_transportOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {f : Vec n × Vec n → ℝ} (hf : IsVelocityPolynomial f) :
    IsVelocityPolynomial (transportOperator b f) := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hf1 : ContDiff ℝ 1 f := hf.memSM.1.of_le (by simp)
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have hbi : ∀ i, IsVelocityPolynomial (fun p : Vec n × Vec n => b p.1 i) := fun i =>
    isVelocityPolynomial_fun_fst (c := fun x => b x i)
      ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp hb) fun z x => by
        simp only [hb_per z x]
  have hA : ∀ i l, IsVelocityPolynomial
      (fun p : Vec n × Vec n => fderiv ℝ b p.1 (EuclideanSpace.single l 1) i) :=
    fun i l => isVelocityPolynomial_fun_fst
      (c := fun x => fderiv ℝ b x (EuclideanSpace.single l 1) i)
      ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp (hDb.clm_apply contDiff_const))
      fun z x => by simp only [isPeriodic_fderiv hb_per z x]
  have hv : ∀ i, IsVelocityPolynomial (fun p : Vec n × Vec n => (b p.1 + p.2) i) := fun i =>
    ((hbi i).add (isVelocityPolynomial_coord i)).of_eq fun p => by simp
  have hB : ∀ i, IsVelocityPolynomial (fun p => transportCoeff b p i) := fun i =>
    (isVelocityPolynomial_finset_sum Finset.univ fun l _ => (hv l).mul (hA i l)).of_eq
      fun p => by
        rw [transportCoeff, continuousLinearMap_apply_eq_sum]
        simp
  have hW : IsVelocityPolynomial (transportWeight b) :=
    (isVelocityPolynomial_finset_sum Finset.univ fun i _ =>
      (isVelocityPolynomial_coord i).mul (hB i)).of_eq fun p => by
        rw [transportWeight, inner_eq_sum]
  have h1 : IsVelocityPolynomial (fun p => ⟪b p.1 + p.2, ∇ (fun x' => f (x', p.2)) p.1⟫) :=
    (isVelocityPolynomial_finset_sum Finset.univ fun i _ =>
      (hv i).mul (hf.fderiv_fst (EuclideanSpace.single i 1))).of_eq fun p => by
        simp only [inner_eq_sum, gradient_apply]
  have h2 : IsVelocityPolynomial
      (fun p => ⟪transportCoeff b p, ∇ (fun y => f (p.1, y)) p.2⟫) :=
    (isVelocityPolynomial_finset_sum Finset.univ fun i _ =>
      (hB i).mul (hf.fderiv_snd i)).of_eq fun p => by
        simp only [inner_eq_sum, gradient_apply]
  exact ((h1.sub h2).add (hW.mul hf)).of_eq fun p => transportOperator_eq_decomposition hb1 hf1 p

end StationaryKFP
