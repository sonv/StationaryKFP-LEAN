/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Kinetic.VelocityPolynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Equiv.Fin.Basic
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Kinetic.VelocityPolynomialSM
import StationaryKFP.Torus.Bounded

/-!
# The first-order profile and the residual are velocity polynomials in `𝒮_M`

The second part of graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual` (`main-ndim-projection.tex`,
commit `1f1676f`, proof of `lem:stationary-kinetic-smoothness`, l.1608–1611): for a smooth
periodic `b` and a smooth periodic density `a`, the corrector `g[a]` of `eq:intro-corrector`
(l.334–338), the first-order profile `a + ε g[a]` and the residual `G a + 𝒯 g[a]` (defined in
`StationaryKFP.Approximation.StationaryProfile`) are polynomials in `y` with smooth periodic
coefficients in `x` (l.1608–1609), hence belong to `𝒮_M` (l.1610–1611).

- `isVelocityPolynomial_kineticCorrector`: `g[a] = −y·(∇ₓ a + c a) − ½ a (y⊗y − Id) : S` is a
  polynomial of degree two in `y`, with coefficients built from `a`, `∇ₓ a`, `c = (D_x b) b` and
  the strain rate `S`.
- `isVelocityPolynomial_firstOrderProfile` and `isVelocityPolynomial_stationaryResidual`: the
  smooth periodic functions `a(x)` and `G a(x) = ∇ₓ·(∇ₓ a + c a)(x)` of the position, plus
  `ε g[a]` and `𝒯 g[a]` (`isVelocityPolynomial_transportOperator`).
- `memSM_kineticCorrector`, `memSM_firstOrderProfile` and `memSM_stationaryResidual` follow by
  `IsVelocityPolynomial.memSM`.

The targets hold for every smooth periodic density `a`, so they are stronger than the node, which
concerns `f_∞^ε = u_ε + ε g[u_ε]` and `R_u^ε = G u_ε + 𝒯 g[u_ε]`. For a normalized solution `u`
of `eq:stationary-approx`, the smoothness and periodicity they need are part of the frozen
solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`); this is the edge
`sec:intro.stationary-densities#approx-smooth` of the node (l.1608). Positivity is not used, and
nothing assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or
the existence or uniqueness of the solution.
-/

public section

open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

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

/-! ## Smooth periodic coefficients -/

/-- A coordinate of a smooth periodic vector field is smooth and periodic. -/
private theorem contDiff_isPeriodic_coord {F : Vec n → Vec n} (hF : ContDiff ℝ ∞ F)
    (hF_per : IsPeriodic F) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => F x i) ∧ IsPeriodic (fun x => F x i) :=
  ⟨(EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp hF, fun z x => by
    simp only [hF_per z x]⟩

/-- A partial derivative `∂ⱼ Fᵢ` of a smooth periodic vector field is smooth and periodic. -/
private theorem contDiff_isPeriodic_partial {F : Vec n → Vec n} (hF : ContDiff ℝ ∞ F)
    (hF_per : IsPeriodic F) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ F x (EuclideanSpace.single j 1) i) ∧
      IsPeriodic (fun x => fderiv ℝ F x (EuclideanSpace.single j 1) i) :=
  ⟨(EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp
      ((contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const), fun z x => by
    simp only [isPeriodic_fderiv hF_per z x]⟩

/-- The vector field `∇ₓ a + a c` of a smooth periodic density `a` is smooth and periodic. -/
private theorem contDiff_isPeriodic_flux {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    ContDiff ℝ ∞ (fun x => ∇ a x + a x • acceleration b x) ∧
      IsPeriodic (fun x => ∇ a x + a x • acceleration b x) :=
  ⟨(contDiff_gradient ha).add (ha.smul (contDiff_acceleration hb)), fun z x => by
    simp only [isPeriodic_gradient ha_per z x, ha_per z x, hb_per.isPeriodic_acceleration z x]⟩

/-- The diffusion operator `G a = ∇ₓ·(∇ₓ a + c a)` of a smooth periodic density `a` is smooth and
periodic. -/
private theorem contDiff_isPeriodic_diffusionOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    ContDiff ℝ ∞ (diffusionOperator b a) ∧ IsPeriodic (diffusionOperator b a) := by
  obtain ⟨hF, hF_per⟩ := contDiff_isPeriodic_flux hb hb_per ha ha_per
  refine ⟨ContDiff.sum (s := Finset.univ) fun i _ => (contDiff_isPeriodic_partial hF hF_per i i).1,
    fun z x => ?_⟩
  show divergence (fun x' => ∇ a x' + a x' • acceleration b x') (x + latticeVec z) =
    divergence (fun x' => ∇ a x' + a x' • acceleration b x') x
  simp only [divergence, isPeriodic_fderiv hF_per z x]

/-! ## The corrector, the first-order profile and the residual -/

/-- **The corrector is a velocity polynomial** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1609 of
`main-ndim-projection.tex`, with `eq:intro-corrector`, l.334–338): for a smooth periodic `b` and a
smooth periodic density `a`, `g[a] = −y·(∇ₓ a + c a) − ½ a (y⊗y − Id) : S` is a polynomial of
degree two in `y` with smooth periodic coefficients. -/
theorem isVelocityPolynomial_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    IsVelocityPolynomial (kineticCorrector b a (∇ a)) := by
  obtain ⟨hF, hF_per⟩ := contDiff_isPeriodic_flux hb hb_per ha ha_per
  have hDb : ∀ i j, ContDiff ℝ ∞ (fun x => jacobianEntry b x i j) ∧
      IsPeriodic (fun x => jacobianEntry b x i j) := fun i j =>
    contDiff_isPeriodic_partial hb hb_per i j
  have hS : ∀ i j, IsVelocityPolynomial (fun p : Vec n × Vec n => strainRate b p.1 i j) :=
    fun i j => isVelocityPolynomial_fun_fst (c := fun x => strainRate b x i j)
      (((hDb i j).1.add (hDb j i).1).div_const 2) fun z x =>
        congrArg₂ (fun s t => (s + t) / 2) ((hDb i j).2 z x) ((hDb j i).2 z x)
  have hH : ∀ i j, IsVelocityPolynomial (fun p : Vec n × Vec n => hermiteQuadratic p.2 i j) :=
    fun i j => (((isVelocityPolynomial_coord i).mul (isVelocityPolynomial_coord j)).sub
      (isVelocityPolynomial_fun_fst (c := fun _ => if i = j then 1 else 0) contDiff_const
        fun _ _ => rfl)).of_eq fun p => rfl
  have h1 : IsVelocityPolynomial
      (fun p : Vec n × Vec n => ⟪p.2, ∇ a p.1 + a p.1 • acceleration b p.1⟫) :=
    (isVelocityPolynomial_finset_sum Finset.univ fun i _ =>
      (isVelocityPolynomial_coord i).mul (isVelocityPolynomial_fun_fst
        (contDiff_isPeriodic_coord hF hF_per i).1 (contDiff_isPeriodic_coord hF hF_per i).2)).of_eq
      fun p => inner_eq_sum _ _
  have h2 : IsVelocityPolynomial (fun p : Vec n × Vec n =>
      a p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j) :=
    (isVelocityPolynomial_fun_fst ha ha_per).mul
      (isVelocityPolynomial_finset_sum Finset.univ fun i _ =>
        isVelocityPolynomial_finset_sum Finset.univ fun j _ => (hH i j).mul (hS i j))
  exact ((h1.const_mul (-1)).sub (h2.const_mul (1 / 2))).of_eq fun p => by
    show -⟪p.2, ∇ a p.1 + a p.1 • acceleration b p.1⟫
        - (1 / 2) * a p.1 * ∑ i, ∑ j, hermiteQuadratic p.2 i j * strainRate b p.1 i j = _
    ring

/-- **The first-order profile is a velocity polynomial** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1609 of
`main-ndim-projection.tex`): for a smooth periodic `b`, a smooth periodic density `a` and every
`ε`, `a + ε g[a]` is a polynomial in `y` with smooth periodic coefficients; for `a = u_ε` this is
`f_∞^ε = u_ε + ε g[u_ε]`. -/
theorem isVelocityPolynomial_firstOrderProfile {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a)
    (ε : ℝ) : IsVelocityPolynomial (firstOrderProfile b ε a) :=
  ((isVelocityPolynomial_fun_fst ha ha_per).add
    ((isVelocityPolynomial_kineticCorrector hb hb_per ha ha_per).const_mul ε)).of_eq
    fun _ => rfl

/-- **The residual is a velocity polynomial** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1609 of
`main-ndim-projection.tex`): for a smooth periodic `b` and a smooth periodic density `a`,
`G a + 𝒯 g[a]` is a polynomial in `y` with smooth periodic coefficients; for `a = u_ε` this is
`R_u^ε = G u_ε + 𝒯 g[u_ε]`. -/
theorem isVelocityPolynomial_stationaryResidual {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    IsVelocityPolynomial (stationaryResidual b a) :=
  ((isVelocityPolynomial_fun_fst (contDiff_isPeriodic_diffusionOperator hb hb_per ha ha_per).1
    (contDiff_isPeriodic_diffusionOperator hb hb_per ha ha_per).2).add
    (isVelocityPolynomial_transportOperator hb hb_per
      (isVelocityPolynomial_kineticCorrector hb hb_per ha ha_per))).of_eq fun _ => rfl

/-- **The corrector belongs to `𝒮_M`** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1611 of
`main-ndim-projection.tex`): for a smooth periodic `b` and a smooth periodic density `a`,
`g[a] ∈ 𝒮_M`. -/
theorem memSM_kineticCorrector {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    MemSM (kineticCorrector b a (∇ a)) :=
  (isVelocityPolynomial_kineticCorrector hb hb_per ha ha_per).memSM

/-- **The first-order profile belongs to `𝒮_M`** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1611 of
`main-ndim-projection.tex`): for a smooth periodic `b`, a smooth periodic density `a` and every
`ε`, `a + ε g[a] ∈ 𝒮_M`; for `a = u_ε` this is `f_∞^ε ∈ 𝒮_M`. -/
theorem memSM_firstOrderProfile {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a)
    (ε : ℝ) : MemSM (firstOrderProfile b ε a) :=
  (isVelocityPolynomial_firstOrderProfile hb hb_per ha ha_per ε).memSM

/-- **The residual belongs to `𝒮_M`** (graph node
`lem:stationary-kinetic-smoothness#polynomial-profile-residual`, l.1608–1611 of
`main-ndim-projection.tex`): for a smooth periodic `b` and a smooth periodic density `a`,
`G a + 𝒯 g[a] ∈ 𝒮_M`; for `a = u_ε` this is `R_u^ε ∈ 𝒮_M`. -/
theorem memSM_stationaryResidual {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : IsPeriodic a) :
    MemSM (stationaryResidual b a) :=
  (isVelocityPolynomial_stationaryResidual hb hb_per ha ha_per).memSM

end StationaryKFP
