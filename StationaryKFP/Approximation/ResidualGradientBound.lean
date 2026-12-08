/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Approximation.Commutator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Approximation.CorrectorDerivativeBounds
import StationaryKFP.Approximation.CorrectorPointwise
import StationaryKFP.Approximation.ResidualBound
import StationaryKFP.Approximation.TransportCoefficients
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.PositionDerivative
import StationaryKFP.Kinetic.ProfileSmoothness
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1

/-!
# The gradient of the residual is bounded by the `H³` norm

This module formalizes the graph node `lem:stationary-residual-gradient-bound#by-H3` of
`main-ndim-projection.tex` (commit `1f1676f`, proof of `lem:stationary-residual-gradient-bound`,
l.3396–3445), together with `Approximation/CorrectorDerivativeBounds`, which proves the corrector
bounds with one more `x`-derivative and `eq:grad-G-by-H3` (l.3396–3406). This module proves the
transport part and the conclusion of the node (l.3408–3445), with the targets of
`Approximation/ResidualBound` and `Approximation/CorrectorDerivativeBounds`. For the kinetic
corrector `g[a]` (`kineticCorrector`) of a density `a`, the transport operator `𝒯`
(`transportOperator`), the diffusion operator `G` (`diffusionOperator`) and the residual
`R = G a + 𝒯 g[a]` (`stationaryResidual`):

- `exists_gradient_transportOperator_kineticCorrector_pointwise_le` (`eq:grad-Tg-pointwise`,
  l.3408–3432): `|∇ₓ(𝒯 g[a])(x, y)| ≤ C (1 + |y|⁵)(|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)`, with `a`
  and its derivatives taken at `x`, for every smooth density `a`;
- `exists_sum_integral_positionPartial_transportOperator_kineticCorrector_sq_le`
  (`eq:grad-Tg-by-H3`, l.3433–3439): `‖∇ₓ(𝒯 g[a])‖²_𝓗 ≤ C ‖a‖²_{H³}` for every smooth periodic
  density `a`;
- `exists_sum_integral_positionPartial_stationaryResidual_sq_le` (l.3440–3445):
  `‖∇ₓ R‖²_𝓗 ≤ C ‖a‖²_{H³}` for every smooth periodic density `a`.

Each constant `C` depends only on `n` and on the smooth periodic drift `b`, and it is chosen before
the density `a`. The norms are as follows: `‖f‖²_𝓗 = ∫ f² ∂gaussianPhaseMeasure`,
`‖∇ₓ f‖²_𝓗 = ∑ₖ ‖∂ₓₖ f‖²_𝓗` (`positionPartial`), `|D^k a(x)|` is the operator norm of
`iteratedFDeriv ℝ k a x`, and
`‖a‖²_{H³} = ‖D³ₓ a‖²_{L²} + ‖D²ₓ a‖²_{L²} + ‖∇ₓ a‖²_{L²} + ‖a‖²_{L²}` over `𝕋ⁿ`
(`torusVolume`). The `𝓗` bounds are stated squared, which is equivalent for an existential
constant.

The proof follows the source. Differentiating `eq:T-decomposition` gives
`∂ₓₖ(𝒯 g) = 𝒯(∂ₓₖ g) + [∂ₓₖ, 𝒯] g` (`positionPartial_transportOperator`), with the commutator
`[∂ₖ, 𝒯] g = (∂ₖ b)·∇ₓ g − (∂ₖ 𝓑)·∇_y g + (∂ₖ W) g` (`transportCommutator`). The term `𝒯(∂ₓₖ g)`
is bounded by the coefficient bound (`exists_abs_transportOperator_le`) at
`f = ∂ₓₖ g`, with the corrector bounds "with one additional `x`-derivative"
(`exists_positionPartial_kineticCorrector_pointwise_le`); it contains `D³ₓ a`. The commutator is
bounded by `|∂ₖ b| ≤ C`, `|∂ₖ 𝓑| ≤ C (1 + |y|)` and `|∂ₖ W| ≤ C (1 + |y|)²` (`eq:B-W-bounds` at
order one: `IsPeriodic.exists_norm_iteratedFDeriv_le`, `norm_iteratedFDeriv_transportCoeff_le`,
`norm_iteratedFDeriv_transportWeight_le`) and the pointwise bounds of `g`, `∇_y g` and `∇ₓ g`
(`exists_kineticCorrector_pointwise_le`). Every weight in `y` that occurs, such as
`(1 + |y|)(1 + |y|²)` or `(1 + |y|)²(1 + |y|²)`, is at most `(1 + |y|)⁴ ≤ 16 (1 + |y|⁵)`, and
`|∇ₓ h| ≤ ∑ₖ |∂ₓₖ h|`. The `𝓗` bounds square the bound of each `∂ₓₖ` and integrate it against
`M(y) dx dy = dx ⊗ M(y) dy`
(`gaussianPhaseMeasure_eq_torusVolume_prod`), with the finite Gaussian moment
`∫ (1 + |y|)¹⁰ M dy` (`integrable_one_add_norm_pow_mul_maxwellian`). For the residual,
`∂ₓₖ R = ∂ₓₖ(G a) + ∂ₓₖ(𝒯 g[a])`, where `|∂ₓₖ(G a)| ≤ |∇ₓ(G a)|` is bounded by
`exists_norm_gradient_diffusionOperator_le`, the pointwise form of `eq:grad-G-by-H3`. The
integrals are Bochner integrals, and each inequality between integrals is proved against a
majorant whose integrability is proved: a continuous function of `x` times a Gaussian moment
in `y`.

The source states these bounds for the solution `u = u_ε` and uses only the formulas of `g[u]`,
`𝒯` and `G u`. They are proved here for every smooth density (the pointwise bound) and for every
smooth periodic density (the `𝓗` bounds), so for a normalized solution `u` of
`eq:stationary-approx` they need only its smoothness and periodicity, which are part of the
frozen solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`). Nothing here
uses the equation or positivity, and nothing assumes the Krein–Rutman theorem, the strong maximum
principle, elliptic regularity, the existence or uniqueness of the solution, `n ≥ 2` or
`∇ₓ·b = 0`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Elementary inequalities -/

/-- `tʲ ≤ 1 + t⁵` for `t ≥ 0` and `j ≤ 5`. -/
private theorem pow_le_one_add_pow_five {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ 5) :
    t ^ j ≤ 1 + t ^ 5 := by
  rcases le_total t 1 with h | h
  · have h₁ : t ^ j ≤ 1 := pow_le_one₀ ht h
    have h₂ : 0 ≤ t ^ 5 := pow_nonneg ht 5
    linarith
  · have h₁ : t ^ j ≤ t ^ 5 := pow_le_pow_right₀ h hj
    linarith

/-- `(1 + t)⁴ ≤ 16 (1 + t⁵)` for `t ≥ 0`. -/
private theorem one_add_pow_four_le {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 4 ≤ 16 * (1 + t ^ 5) := by
  have h₁ : t ≤ 1 + t ^ 5 := by simpa using pow_le_one_add_pow_five ht (j := 1) (by norm_num)
  have h₂ := pow_le_one_add_pow_five ht (j := 2) (by norm_num)
  have h₃ := pow_le_one_add_pow_five ht (j := 3) (by norm_num)
  have h₄ := pow_le_one_add_pow_five ht (j := 4) (by norm_num)
  have h₅ := pow_nonneg ht 5
  have e : (1 + t) ^ 4 = 1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 := by ring
  rw [e]
  linarith

/-- `(1 + t⁵)² ≤ (1 + t)¹⁰` for `t ≥ 0`. -/
private theorem one_add_pow_five_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + t ^ 5) ^ 2 ≤ (1 + t) ^ 10 := by
  have h : 1 + t ^ 5 ≤ (1 + t) ^ 5 := by
    have e : (1 + t) ^ 5 = 1 + t ^ 5 + (5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4) := by ring
    have h₀ : 0 ≤ 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 := by positivity
    rw [e]
    linarith
  calc (1 + t ^ 5) ^ 2 ≤ ((1 + t) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = (1 + t) ^ 10 := by ring

/-- `(s₁ + s₂ + s₃ + s₄)² ≤ 4 (s₁² + s₂² + s₃² + s₄²)`. -/
private theorem add_four_sq_le (s₁ s₂ s₃ s₄ : ℝ) :
    (s₁ + s₂ + s₃ + s₄) ^ 2 ≤ 4 * (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2) := by
  nlinarith [sq_nonneg (s₁ - s₂), sq_nonneg (s₁ - s₃), sq_nonneg (s₁ - s₄),
    sq_nonneg (s₂ - s₃), sq_nonneg (s₂ - s₄), sq_nonneg (s₃ - s₄)]

/-- The arithmetic of the bound for `𝒯(∂ₓₖ g)`, with `u = 1 + |y|` and `q = 1 + |y|²`: from
`T ≤ C₁ (u (X + Y) + u² Z)`, `X ≤ C₂ q S₃`, `Y ≤ C₂ u S₂` and `Z ≤ C₂ q S₂`, where `S₂ ≤ S₃`,
it follows that `T ≤ 3 C₁ C₂ u⁴ S₃`. -/
private theorem arith_transport {C₁ C₂ u q S₂ S₃ T X Y Z : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hu : 1 ≤ u) (hq : q ≤ u ^ 2) (hS₂ : 0 ≤ S₂) (hS₂₃ : S₂ ≤ S₃)
    (hT : T ≤ C₁ * (u * (X + Y) + u ^ 2 * Z)) (hX : X ≤ C₂ * q * S₃) (hY : Y ≤ C₂ * u * S₂)
    (hZ : Z ≤ C₂ * q * S₂) : T ≤ 3 * C₁ * C₂ * u ^ 4 * S₃ := by
  have hS₃ : 0 ≤ S₃ := hS₂.trans hS₂₃
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hX' : X ≤ C₂ * u ^ 2 * S₃ := hX.trans (by gcongr)
  have hY' : Y ≤ C₂ * u * S₃ := hY.trans (by gcongr)
  have hZ' : Z ≤ C₂ * u ^ 2 * S₃ := hZ.trans (by gcongr)
  have h₃ : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
  have h₂ : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
  have hc : 0 ≤ C₁ * C₂ * S₃ := by positivity
  calc T ≤ C₁ * (u * (X + Y) + u ^ 2 * Z) := hT
    _ ≤ C₁ * (u * (C₂ * u ^ 2 * S₃ + C₂ * u * S₃) + u ^ 2 * (C₂ * u ^ 2 * S₃)) := by gcongr
    _ = C₁ * C₂ * S₃ * (u ^ 3 + u ^ 2 + u ^ 4) := by ring
    _ ≤ C₁ * C₂ * S₃ * (3 * u ^ 4) := by
        gcongr
        linarith
    _ = 3 * C₁ * C₂ * u ^ 4 * S₃ := by ring

/-- The arithmetic of the bound for the commutator `[∂ₓₖ, 𝒯] g`, with `u = 1 + |y|` and
`q = 1 + |y|²`: from `P ≤ B`, `X ≤ C₃ q S₂`, `Q ≤ C₄ u`, `Y ≤ C₃ u S₁`, `R ≤ C₅ u²` and
`Z ≤ C₃ q S₁`, where `S₁ ≤ S₃` and `S₂ ≤ S₃`, it follows that
`P X + Q Y + R Z ≤ C₃ (B + C₄ + C₅) u⁴ S₃`. -/
private theorem arith_commutator {B C₃ C₄ C₅ u q S₁ S₂ S₃ P X Q Y R Z : ℝ} (hB : 0 ≤ B)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hu : 1 ≤ u) (hq : q ≤ u ^ 2)
    (hS₁ : 0 ≤ S₁) (hS₁₃ : S₁ ≤ S₃) (hS₂ : 0 ≤ S₂) (hS₂₃ : S₂ ≤ S₃) (hX₀ : 0 ≤ X)
    (hY₀ : 0 ≤ Y) (hZ₀ : 0 ≤ Z) (hP : P ≤ B) (hX : X ≤ C₃ * q * S₂) (hQ : Q ≤ C₄ * u)
    (hY : Y ≤ C₃ * u * S₁) (hR : R ≤ C₅ * u ^ 2) (hZ : Z ≤ C₃ * q * S₁) :
    P * X + Q * Y + R * Z ≤ C₃ * (B + C₄ + C₅) * u ^ 4 * S₃ := by
  have hS₃ : 0 ≤ S₃ := hS₂.trans hS₂₃
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hq₄ : q ≤ u ^ 4 := hq.trans (pow_le_pow_right₀ hu (by norm_num))
  have hu₃ : u ≤ u ^ 3 := le_self_pow₀ hu (by norm_num)
  have hX' : X ≤ C₃ * u ^ 4 * S₃ := hX.trans (by gcongr)
  have hY' : Y ≤ C₃ * u ^ 3 * S₃ := hY.trans (by gcongr)
  have hZ' : Z ≤ C₃ * u ^ 2 * S₃ := hZ.trans (by gcongr)
  calc P * X + Q * Y + R * Z
      ≤ B * (C₃ * u ^ 4 * S₃) + C₄ * u * (C₃ * u ^ 3 * S₃) + C₅ * u ^ 2 * (C₃ * u ^ 2 * S₃) := by
        gcongr
    _ = C₃ * (B + C₄ + C₅) * u ^ 4 * S₃ := by ring

/-- The final arithmetic: from `T ≤ c₁ (1 + t)⁴ S` and `M ≤ c₂ (1 + t)⁴ S`, it follows that
`T + M ≤ 16 (c₁ + c₂)(1 + t⁵) S`. -/
private theorem arith_final {T M c₁ c₂ t S : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ht : 0 ≤ t)
    (hS : 0 ≤ S) (hT : T ≤ c₁ * (1 + t) ^ 4 * S) (hM : M ≤ c₂ * (1 + t) ^ 4 * S) :
    T + M ≤ 16 * (c₁ + c₂) * (1 + t ^ 5) * S := by
  have h := one_add_pow_four_le ht
  calc T + M ≤ c₁ * (1 + t) ^ 4 * S + c₂ * (1 + t) ^ 4 * S := add_le_add hT hM
    _ = (c₁ + c₂) * (1 + t) ^ 4 * S := by ring
    _ ≤ (c₁ + c₂) * (16 * (1 + t ^ 5)) * S := by gcongr
    _ = 16 * (c₁ + c₂) * (1 + t ^ 5) * S := by ring

/-! ### Derivatives in coordinates -/

/-- A partial derivative is bounded by the gradient: `|∂ₖ f(x)| ≤ |∇ f(x)|`. -/
private theorem abs_fderiv_single_le (f : Vec n → ℝ) (x : Vec n) (k : Fin n) :
    |fderiv ℝ f x (EuclideanSpace.single k 1)| ≤ ‖∇ f x‖ := by
  rw [← gradient_apply, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ k

/-- The gradient is bounded by the partial derivatives: `|∇ f(x)| ≤ ∑ₖ |∂ₖ f(x)|`. -/
private theorem norm_gradient_le_sum_abs (f : Vec n → ℝ) (x : Vec n) :
    ‖∇ f x‖ ≤ ∑ k, |fderiv ℝ f x (EuclideanSpace.single k 1)| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (∇ f x)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, gradient_apply]
  simp

/-- A continuous linear map at a coordinate unit vector: `‖L eₖ‖ ≤ ‖L‖`. -/
private theorem norm_apply_single_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec n →L[ℝ] F) (k : Fin n) : ‖L (EuclideanSpace.single k 1)‖ ≤ ‖L‖ :=
  (L.le_opNorm _).trans_eq (by simp)

/-! ### Smoothness -/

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

/-- The position derivative of a smooth function is smooth: `∂ₖ F = DF(eₖ, 0)`. -/
private theorem contDiff_positionPartial {F : Vec n × Vec n → ℝ} (hF : ContDiff ℝ ∞ F)
    (k : Fin n) : ContDiff ℝ ∞ (positionPartial k F) := by
  have h : positionPartial k F = fun p => fderiv ℝ F p (EuclideanSpace.single k 1, 0) := by
    funext p
    have hd : HasFDerivAt (fun x' => F (x', p.2))
        ((fderiv ℝ F (p.1, p.2)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) p.1 :=
      (hF.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.1
        (hasFDerivAt_prodMk_left p.1 p.2)
    rw [positionPartial, hd.fderiv]
    rfl
  rw [h]
  exact (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

/-- The diffusion operator `G a = ∇ₓ·(∇ₓ a + c a)` of a smooth density is smooth. -/
private theorem contDiff_diffusionOperator {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (diffusionOperator b a) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ fun x => ∇ a x + a x • acceleration b x) :=
    (contDiff_infty_iff_fderiv.1
      ((contDiff_gradient ha).add (ha.smul (contDiff_acceleration hb)))).2
  show ContDiff ℝ ∞ fun x => ∑ i, fderiv ℝ (fun x => ∇ a x + a x • acceleration b x) x
    (EuclideanSpace.single i 1) i
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp
    (hF.clm_apply contDiff_const)

/-! ### One position derivative, pointwise -/

/-- **One position derivative of `𝒯 g[a]`, pointwise** (l.3408–3432): there is `K`, depending
only on `n` and `b`, such that for every smooth density `a`, every `k` and all `x`, `y`,
`|∂ₓₖ(𝒯 g[a])(x, y)| ≤ K (1 + |y|⁵)(|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)`. The proof writes
`∂ₓₖ(𝒯 g) = 𝒯(∂ₓₖ g) + [∂ₓₖ, 𝒯] g` and bounds both terms by a constant times
`(1 + |y|)⁴ (|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)`. -/
private theorem exists_abs_positionPartial_transportOperator_kineticCorrector_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → ∀ (k : Fin n) (x y : Vec n),
      |positionPartial k (transportOperator b (kineticCorrector b a (∇ a))) (x, y)| ≤
        K * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_transportOperator_le hb hb_per
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_positionPartial_kineticCorrector_pointwise_le hb hb_per
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_kineticCorrector_pointwise_le hb hb_per
  obtain ⟨B, hB0, hB⟩ := hb_per.exists_norm_iteratedFDeriv_le hb 1
  obtain ⟨C₄, hC₄⟩ := norm_iteratedFDeriv_transportCoeff_le hb hb_per 1
  obtain ⟨C₅, hC₅⟩ := norm_iteratedFDeriv_transportWeight_le hb hb_per 1
  have hC₄0 : 0 ≤ C₄ := by simpa using (norm_nonneg _).trans (hC₄ 0 0)
  have hC₅0 : 0 ≤ C₅ := by simpa using (norm_nonneg _).trans (hC₅ 0 0)
  refine ⟨16 * (3 * C₁ * C₂ + C₃ * (B + C₄ + C₅)), by positivity, fun a ha k x y => ?_⟩
  have hg : ContDiff ℝ ∞ (kineticCorrector b a (∇ a)) := contDiff_kineticCorrector hb ha
  -- the corrector bounds with and without one more `x`-derivative, and the bound for `𝒯(∂ₓₖ g)`
  obtain ⟨hX₀, hXy, hXx⟩ := hC₂ a (ha.of_le (by simp)) k x y
  obtain ⟨hg₀, hgy, hgx⟩ := hC₃ a (ha.of_le (by simp)) x y
  have hT := hC₁ (positionPartial k (kineticCorrector b a (∇ a)))
    ((contDiff_positionPartial hg k).of_le (by simp)) x y
  -- the coefficients of the commutator, `eq:B-W-bounds` at order one
  have e₁ : ‖fderiv ℝ b x (EuclideanSpace.single k 1)‖ ≤ B := by
    have h := hB x
    rw [norm_iteratedFDeriv_one] at h
    exact (norm_apply_single_le _ k).trans h
  have e₂ : ‖fderiv ℝ (fun x' => transportCoeff b (x', y)) x (EuclideanSpace.single k 1)‖ ≤
      C₄ * (1 + ‖y‖) := by
    have h := hC₄ x y
    rw [norm_iteratedFDeriv_one] at h
    exact (norm_apply_single_le _ k).trans h
  have e₃ : |fderiv ℝ (fun x' => transportWeight b (x', y)) x (EuclideanSpace.single k 1)| ≤
      C₅ * (1 + ‖y‖) ^ 2 := by
    have h := hC₅ x y
    rw [norm_iteratedFDeriv_one] at h
    rw [← Real.norm_eq_abs]
    exact (norm_apply_single_le _ k).trans h
  -- the commutator, by the triangle and Cauchy–Schwarz inequalities
  have hcomm : |transportCommutator b k (kineticCorrector b a (∇ a)) (x, y)| ≤
      ‖fderiv ℝ b x (EuclideanSpace.single k 1)‖ *
          ‖∇ (fun x' => kineticCorrector b a (∇ a) (x', y)) x‖
        + ‖fderiv ℝ (fun x' => transportCoeff b (x', y)) x (EuclideanSpace.single k 1)‖ *
          ‖∇ (fun y' => kineticCorrector b a (∇ a) (x, y')) y‖
        + |fderiv ℝ (fun x' => transportWeight b (x', y)) x (EuclideanSpace.single k 1)| *
          |kineticCorrector b a (∇ a) (x, y)| := by
    simp only [transportCommutator]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))) (abs_mul _ _).le)
  -- the powers of `1 + |y|` and the sums of derivatives of `a`
  have hy := norm_nonneg y
  have hu : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right hy
  have hq : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith
  have hD₃ := norm_nonneg (iteratedFDeriv ℝ 3 a x)
  have hD₂ := norm_nonneg (iteratedFDeriv ℝ 2 a x)
  have hS₂₃ : ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| ≤
      ‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| := by linarith
  have hS₁₃ : |a x| + ‖∇ a x‖ ≤
      ‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| := by linarith
  have hTk := arith_transport hC₁0 hC₂0 hu hq (by positivity) hS₂₃ hT hXx hXy hX₀
  have hCk := arith_commutator hB0 hC₃0 hC₄0 hC₅0 hu hq (by positivity) hS₁₃ (by positivity)
    hS₂₃ (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) e₁ hgx e₂ hgy e₃ hg₀
  rw [positionPartial_transportOperator hb hg k (x, y)]
  exact (abs_add_le _ _).trans
    (arith_final (by positivity) (by positivity) hy (by positivity) hTk (hcomm.trans hCk))

/-- **One position derivative of the residual, pointwise** (l.3440–3445): there is `K`,
depending only on `n` and `b`, such that for every smooth periodic density `a`, every `k` and
all `x`, `y`, `|∂ₓₖ R(x, y)| ≤ K (1 + |y|⁵)(|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)`, where
`R = G a + 𝒯 g[a]`. Here `∂ₓₖ R = ∂ₓₖ(G a) + ∂ₓₖ(𝒯 g[a])`, and `|∂ₓₖ(G a)| ≤ |∇ₓ(G a)|`. -/
private theorem exists_abs_positionPartial_stationaryResidual_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∀ (k : Fin n) (x y : Vec n), |positionPartial k (stationaryResidual b a) (x, y)| ≤
        K * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_abs_positionPartial_transportOperator_kineticCorrector_le hb hb_per
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradient_diffusionOperator_le hb hb_per
  refine ⟨L + K, by positivity, fun a ha ha_per k x y => ?_⟩
  have hR : ContDiff ℝ ∞ (stationaryResidual b a) :=
    (memSM_stationaryResidual hb hb_per ha ha_per).1
  have hGd : DifferentiableAt ℝ (diffusionOperator b a) x :=
    (contDiff_diffusionOperator hb ha).differentiable (by simp) x
  have hRd : DifferentiableAt ℝ (fun x' => stationaryResidual b a (x', y)) x :=
    (hR.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  -- `∂ₓₖ R = ∂ₓₖ(G a) + ∂ₓₖ(𝒯 g[a])`
  have hTe : (fun x' => transportOperator b (kineticCorrector b a (∇ a)) (x', y)) =
      fun x' => stationaryResidual b a (x', y) - diffusionOperator b a x' :=
    funext fun _ => (add_sub_cancel_left _ _).symm
  have hsplit : positionPartial k (stationaryResidual b a) (x, y) =
      fderiv ℝ (diffusionOperator b a) x (EuclideanSpace.single k 1)
        + positionPartial k (transportOperator b (kineticCorrector b a (∇ a))) (x, y) := by
    show fderiv ℝ (fun x' => stationaryResidual b a (x', y)) x (EuclideanSpace.single k 1) =
      fderiv ℝ (diffusionOperator b a) x (EuclideanSpace.single k 1)
        + fderiv ℝ (fun x' => transportOperator b (kineticCorrector b a (∇ a)) (x', y)) x
          (EuclideanSpace.single k 1)
    rw [hTe, fderiv_fun_sub hRd hGd, sub_apply]
    ring
  have h₁ : |fderiv ℝ (diffusionOperator b a) x (EuclideanSpace.single k 1)| ≤
      L * (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
    (abs_fderiv_single_le _ x k).trans (hL a (ha.of_le (by simp)) x)
  have h₂ := hK a ha k x y
  have h₅ : 0 ≤ ‖y‖ ^ 5 := by positivity
  have hS : 0 ≤ ‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| := by
    positivity
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ L * (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)
        + K * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
        add_le_add h₁ h₂
    _ ≤ (L + K) * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        nlinarith [mul_nonneg (mul_nonneg hL0 h₅) hS]

/-! ### Integration against `M(y) dx dy` -/

/-- `g ∈ L¹(M dy)` when `g M ∈ L¹(dy)`. -/
private theorem integrable_gaussianVelocityMeasure_of_integrable_mul {g : Vec n → ℝ}
    (hg : Integrable fun y => g y * maxwellian y) : Integrable g gaussianVelocityMeasure := by
  rw [gaussianVelocityMeasure, integrable_withDensity_iff_integrable_smul'
    measurable_ofReal_maxwellian (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hg.congr (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (maxwellian_pos y).le, smul_eq_mul, mul_comm]

/-- The continuous majorant `|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|` of a smooth density. -/
private theorem continuous_sum_norm_iteratedFDeriv {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) :
    Continuous fun x =>
      ‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x| :=
  (((ha.continuous_iteratedFDeriv (m := 3) (by simp)).norm.add
    (ha.continuous_iteratedFDeriv (m := 2) (by simp)).norm).add
    (continuous_gradient (ha.of_le (by simp))).norm).add ha.continuous.abs

/-- `∫ (|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)² ≤ 4 ‖a‖²_{H³}` on `𝕋ⁿ`, for a smooth density `a`. -/
private theorem integral_sq_sum_norm_iteratedFDeriv_le {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∫ x, (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) ^ 2
        ∂torusVolume ≤
      4 * (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
        + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
        + ∫ x, a x ^ 2 ∂torusVolume) := by
  have i3 : Integrable (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous
      (ha.continuous_iteratedFDeriv (m := 3) (by simp)).norm).integrable_sq
  have i2 : Integrable (fun x => ‖iteratedFDeriv ℝ 2 a x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous
      (ha.continuous_iteratedFDeriv (m := 2) (by simp)).norm).integrable_sq
  have i1 : Integrable (fun x => ‖∇ a x‖ ^ 2) torusVolume :=
    (memLp_torus_of_continuous (continuous_gradient (ha.of_le (by simp))).norm).integrable_sq
  have i0 : Integrable (fun x => a x ^ 2) torusVolume :=
    (memLp_torus_of_continuous ha.continuous).integrable_sq
  have i32 : Integrable
      (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2) torusVolume :=
    i3.add i2
  have i321 : Integrable (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
      + ‖∇ a x‖ ^ 2) torusVolume := i32.add i1
  have i3210 : Integrable (fun x => ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 a x‖ ^ 2
      + ‖∇ a x‖ ^ 2 + a x ^ 2) torusVolume := i321.add i0
  rw [← integral_add i3 i2, ← integral_add i32 i1, ← integral_add i321 i0,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (i3210.const_mul 4)
    (ae_of_all _ fun x => ?_)
  have h := add_four_sq_le ‖iteratedFDeriv ℝ 3 a x‖ ‖iteratedFDeriv ℝ 2 a x‖ ‖∇ a x‖ |a x|
  rw [sq_abs] at h
  exact h

/-- **Squaring and integrating against `M(y) dx dy`** (l.3433–3439): if
`|h(x, y)| ≤ K (1 + |y|⁵) S(x)` with `S` continuous, then
`∫ h² M dx dy ≤ K² (∫ (1 + |y|)¹⁰ M dy) ∫_{𝕋ⁿ} S²`. -/
private theorem integral_sq_le_of_abs_le_pow_five {h : Vec n × Vec n → ℝ} {S : Vec n → ℝ}
    (hS : Continuous S) {K : ℝ} (hh : ∀ x y, |h (x, y)| ≤ K * (1 + ‖y‖ ^ 5) * S x) :
    ∫ p, h p ^ 2 ∂gaussianPhaseMeasure ≤
      K ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure) *
        ∫ x, S x ^ 2 ∂torusVolume := by
  have hG : Integrable (fun y : Vec n => K ^ 2 * (1 + ‖y‖) ^ 10) gaussianVelocityMeasure :=
    (integrable_gaussianVelocityMeasure_of_integrable_mul
      (integrable_one_add_norm_pow_mul_maxwellian 10)).const_mul _
  have hmaj := (memLp_torus_of_continuous hS).integrable_sq.mul_prod hG
  rw [gaussianPhaseMeasure_eq_torusVolume_prod]
  calc ∫ p, h p ^ 2 ∂torusVolume.prod gaussianVelocityMeasure
      ≤ ∫ p, S p.1 ^ 2 * (K ^ 2 * (1 + ‖p.2‖) ^ 10)
          ∂torusVolume.prod gaussianVelocityMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hmaj
          (ae_of_all _ fun p => ?_)
        obtain ⟨x, y⟩ := p
        have hy := norm_nonneg y
        calc h (x, y) ^ 2 = |h (x, y)| ^ 2 := (sq_abs _).symm
          _ ≤ (K * (1 + ‖y‖ ^ 5) * S x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hh x y) 2
          _ = S x ^ 2 * (K ^ 2 * (1 + ‖y‖ ^ 5) ^ 2) := by ring
          _ ≤ S x ^ 2 * (K ^ 2 * (1 + ‖y‖) ^ 10) := by
              gcongr
              exact one_add_pow_five_sq_le hy
    _ = (∫ x, S x ^ 2 ∂torusVolume) *
          ∫ y : Vec n, K ^ 2 * (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure :=
        integral_prod_mul (fun x => S x ^ 2) fun y : Vec n => K ^ 2 * (1 + ‖y‖) ^ 10
    _ = _ := by
        rw [integral_const_mul]
        ring

/-- **Squaring, integrating and summing over `k`**: if every `hₖ` satisfies
`|hₖ(x, y)| ≤ K (1 + |y|⁵)(|D³ₓ a| + |D²ₓ a| + |∇ₓ a| + |a|)` for a smooth density `a`, then
`∑ₖ ‖hₖ‖²_𝓗 ≤ n K² (∫ (1 + |y|)¹⁰ M dy) 4 ‖a‖²_{H³}`. -/
private theorem sum_integral_sq_le_of_abs_le {a : Vec n → ℝ} (ha : ContDiff ℝ ∞ a)
    {h : Fin n → Vec n × Vec n → ℝ} {K : ℝ}
    (hh : ∀ (k : Fin n) (x y : Vec n), |h k (x, y)| ≤ K * (1 + ‖y‖ ^ 5) *
      (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|)) :
    ∑ k, ∫ p, h k p ^ 2 ∂gaussianPhaseMeasure ≤
      n * (K ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure) * 4) *
        (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
  have hI : 0 ≤ ∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure :=
    integral_nonneg fun y => by positivity
  calc ∑ k, ∫ p, h k p ^ 2 ∂gaussianPhaseMeasure
      ≤ ∑ _k : Fin n, K ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure) *
          (4 * (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
            + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
            + ∫ x, a x ^ 2 ∂torusVolume)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (integral_sq_le_of_abs_le_pow_five (continuous_sum_norm_iteratedFDeriv ha)
          (hh k)).trans ?_
        gcongr
        exact integral_sq_sum_norm_iteratedFDeriv_le ha
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### The targets -/

/-- **The pointwise bound for `∇ₓ(𝒯 g[u])`** `eq:grad-Tg-pointwise` (graph node
`lem:stationary-residual-gradient-bound#by-H3`, l.3408–3432): there is `C`, depending only on `n`
and `b`, such that for every smooth density `a` and all `x`, `y`,
`|∇ₓ(𝒯 g[a])(x, y)| ≤ C (1 + |y|⁵)(|D³ₓ a(x)| + |D²ₓ a(x)| + |∇ₓ a(x)| + |a(x)|)`. -/
theorem exists_gradient_transportOperator_kineticCorrector_pointwise_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → ∀ x y : Vec n,
      ‖∇ (fun x' => transportOperator b (kineticCorrector b a (∇ a)) (x', y)) x‖ ≤
        C * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_abs_positionPartial_transportOperator_kineticCorrector_le hb hb_per
  refine ⟨n * K, by positivity, fun a ha x y => ?_⟩
  calc _ ≤ ∑ k, |fderiv ℝ (fun x' => transportOperator b (kineticCorrector b a (∇ a)) (x', y))
          x (EuclideanSpace.single k 1)| := norm_gradient_le_sum_abs _ x
    _ ≤ ∑ _k : Fin n, K * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) :=
        Finset.sum_le_sum fun k _ => hK a ha k x y
    _ = n * K * (1 + ‖y‖ ^ 5) *
          (‖iteratedFDeriv ℝ 3 a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ + ‖∇ a x‖ + |a x|) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The `𝓗` bound for `∇ₓ(𝒯 g[u])` by the `H³` norm** `eq:grad-Tg-by-H3` (graph node
`lem:stationary-residual-gradient-bound#by-H3`, l.3433–3439), squared: there is `C`, depending
only on `n` and `b`, such that for every smooth periodic density `a`,
`‖∇ₓ(𝒯 g[a])‖²_𝓗 ≤ C ‖a‖²_{H³}`, where `‖∇ₓ f‖²_𝓗 = ∑ₖ ‖∂ₓₖ f‖²_𝓗`. -/
theorem exists_sum_integral_positionPartial_transportOperator_kineticCorrector_sq_le
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∑ k, ∫ p, positionPartial k (transportOperator b (kineticCorrector b a (∇ a))) p ^ 2
          ∂gaussianPhaseMeasure ≤
        C * (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_abs_positionPartial_transportOperator_kineticCorrector_le hb hb_per
  have hI : 0 ≤ ∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure :=
    integral_nonneg fun y => by positivity
  exact ⟨n * (K ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure) * 4),
    by positivity, fun a ha _ => sum_integral_sq_le_of_abs_le ha (hK a ha)⟩

/-- **The gradient of the residual is bounded by the `H³` norm** (graph node
`lem:stationary-residual-gradient-bound#by-H3`; proof of `lem:stationary-residual-gradient-bound`,
l.3440–3445), squared: there is `C`, depending only on `n` and `b`, such that for every smooth
periodic density `a`, the residual `R = G a + 𝒯 g[a]` satisfies `‖∇ₓ R‖²_𝓗 ≤ C ‖a‖²_{H³}`. For
`a = u_ε` this is `‖∇ₓ R_u^ε‖_𝓗 ≤ C_b ‖u‖_{H³}`. -/
theorem exists_sum_integral_positionPartial_stationaryResidual_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Vec n → ℝ, ContDiff ℝ ∞ a → IsPeriodic a →
      ∑ k, ∫ p, positionPartial k (stationaryResidual b a) p ^ 2 ∂gaussianPhaseMeasure ≤
        C * (∫ x, ‖iteratedFDeriv ℝ 3 a x‖ ^ 2 ∂torusVolume
          + ∫ x, ‖iteratedFDeriv ℝ 2 a x‖ ^ 2 ∂torusVolume + ∫ x, ‖∇ a x‖ ^ 2 ∂torusVolume
          + ∫ x, a x ^ 2 ∂torusVolume) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_positionPartial_stationaryResidual_le hb hb_per
  have hI : 0 ≤ ∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure :=
    integral_nonneg fun y => by positivity
  exact ⟨n * (K ^ 2 * (∫ y : Vec n, (1 + ‖y‖) ^ 10 ∂gaussianVelocityMeasure) * 4),
    by positivity, fun a ha ha_per => sum_integral_sq_le_of_abs_le ha (hK a ha ha_per)⟩

end StationaryKFP
