/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
import StationaryKFP.Approximation.ResidualMoments
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.DifferentiatedEquation
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.StationaryBounds
import StationaryKFP.Macroscopic.StationaryH3Estimate
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.L2NormIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The first moment of the residual

The lemma `lem:stationary-residual-first-moment` of `main-ndim-projection.tex` (commit `1f1676f`,
`eq:stationary-residual-first-moment`, l.3451–3462, proof l.3464–3537) and its step
`#advective-derivative` (l.3490–3534). For `n ≥ 2`, smooth periodic `b`
with `∇ₓ·b = 0`, `0 < ε ≤ 1` and the normalized smooth solution `u` of `eq:stationary-approx`
(l.228–231), with `c = (D_x b) b` (l.160–163) and `α = ∇ₓu + c u`, this module proves:
* `exists_integral_inner_gradient_partial_sq_le`, the step (graph node
  `lem:stationary-residual-first-moment#advective-derivative`): `‖b·∇ₓ∂ᵢu‖²_{L²} ≤ C_b` and
  `‖(b·∇ₓ)αᵢ‖²_{L²} ≤ C_b` for every `i`;
* `exists_sum_integral_maxwellianProjection_coord_mul_stationaryResidual_sq_le`, the lemma:
  `‖∫ y R_u^ε M dy‖²_{L²} = Σᵢ ∫ Π(yᵢ R_u^ε)² ≤ C_b`, the square of
  `eq:stationary-residual-first-moment`.
Each constant is chosen before `ε`, `u` and `i` and depends only on `n` and `b`. Squared `L²`
norms are real integrals over `torusVolume`, and the components of the first moment `∫ y R M dy`
are `Π(yᵢR) = maxwellianProjection (fun q => q.2 i * R q)`.

The routes are the source's.
* `#advective-derivative`. The differentiated equation
  `b·∇ₓ∂ᵢu = εΔₓ∂ᵢu + ε∂ᵢ∇ₓ·(cu) − (∂ᵢb)·∇ₓu` (l.3501–3527;
  `IsCorrectedStationaryDensity.inner_gradient_partial_eq`, graph node
  `lem:stationary-H3-estimate#differentiated-equation`), squared at every point,
  gives `‖b·∇ₓ∂ᵢu‖² ≤ 3ε² ‖Δₓ∂ᵢu‖² + 3ε² ‖∂ᵢ∇ₓ·(cu)‖² + 3 |D b|²_∞ ‖∇ₓu‖²`. Of
  `lem:stationary-H3-estimate` (`Macroscopic/StationaryH3Estimate`), Step 2 gives
  `ε ‖Δₓ∂ᵢu‖² ≤ C ε⁻¹` (`exists_integral_sum_sq_third_partials_le_div_sq`), and the pointwise
  bound `(∂ᵢ∇ₓ·(cu))² ≤ C (|D²ₓu|² + |∇ₓu|² + u²)`
  (`exists_partial_divergence_smul_acceleration_sq_le`) with Step 1, `ε ‖D²ₓu‖² ≤ C`
  (`exists_mul_integral_sum_sq_second_partials_le`), bounds the second term. Of
  `thm:stationary-bounds`, `eq:u-H1` gives `‖∇ₓu‖²_{L²} ≤ C`
  (`exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity`), and the upper bound of
  `eq:u-uniform-positive` with `u > 0` gives `‖u‖²_{L²} ≤ C`
  (`exists_forall_le_of_isCorrectedStationaryDensity`); `ε ≤ 1` closes the bound (l.3528–3534).
  Then `αᵢ = ∂ᵢu + u cᵢ`, so the product rule gives
  `(b·∇ₓ)αᵢ = b·∇ₓ∂ᵢu + u (b·∇ₓcᵢ) + cᵢ (b·∇ₓu)` (l.3490–3499), and the last two terms are at
  most `C (|∇ₓu| + |u|)` at every point, since `b`, `c` and `D c` are bounded (l.3500).
* The lemma. `Π(yᵢR) = Π(yᵢ 𝒯g[u]) = −(b·∇ₓ)αᵢ − Σₘ ∂ₘ(u Sᵢₘ) − Σₘ Aᵢₘ αₘ` with `A = D_x b`
  (`eq:first-moment-Tg-formula`, l.3465–3485; `maxwellianProjection_coord_mul_stationaryResidual`
  and `maxwellianProjection_coord_mul_transportOperator_kineticCorrector`, graph node
  `lem:stationary-residual-first-moment#moment-formula`). The last two terms are
  at most `C (|∇ₓu| + |u|)` at every point, since `∂ₘ(u Sᵢₘ) = u ∂ₘSᵢₘ + Sᵢₘ ∂ₘu` and `S`,
  `D S`, `A` and `c` are bounded (l.3487–3489). So `#advective-derivative` and
  `thm:stationary-bounds` bound `∫ Π(yᵢR)²`, and summing over `i` gives the lemma
  (l.3535–3536).
The coefficients are continuous and periodic, hence bounded (`IsPeriodic.exists_norm_le`). A
pointwise bound of a square by continuous functions is integrated with `integral_mono_of_nonneg`
and `integrable_torusVolume_of_continuous`, and `torusL2Norm` is read as a real integral with
`Torus/L2NormIntegral`.

The smoothness, the periodicity and the normalization of the solution `u` are part of the frozen
solution class `IsCorrectedStationaryDensity` (`Defs`). Its positivity, used for
`‖u‖²_{L²} ≤ C`, is the proved `IsCorrectedStationaryDensity.pos`. Nothing here
assumes the Krein–Rutman theorem, the strong maximum principle, elliptic regularity, or the
existence or uniqueness of the solution: the solution `u` is given.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Calculus helpers -/

/-- The derivative along `v` is the inner product with the gradient: `⟪v, ∇f(x)⟫ = Df(x) v`. -/
private theorem inner_gradient_eq_fderiv (f : Vec n → ℝ) (x v : Vec n) :
    ⟪v, ∇ f x⟫ = fderiv ℝ f x v := by
  rw [inner_gradient_right, conj_trivial]

/-- The Laplacian of a `C²` function is continuous. -/
private theorem continuous_laplacian_of_contDiff_two {w : Vec n → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (Δ w) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ w)) :=
    (hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  rw [show Δ w = fun x => ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) from funext (laplacian_eq_sum w)]
  exact continuous_finsetSum _ fun j _ =>
    (hD2.clm_apply continuous_const).clm_apply continuous_const

/-- The divergence of a smooth vector field is smooth. -/
private theorem contDiff_divergence_of_contDiff {F : Vec n → Vec n} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (divergence F) := by
  show ContDiff ℝ ∞ fun x => ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp
    ((contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const)

/-- A partial derivative is bounded by the gradient: `|∂ₖu(x)| ≤ |∇u(x)|`. -/
private theorem abs_fderiv_single_le_norm_gradient (u : Vec n → ℝ) (x : Vec n) (k : Fin n) :
    |fderiv ℝ u x (EuclideanSpace.single k 1)| ≤ ‖∇ u x‖ := by
  rw [← gradient_apply, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

/-- `‖L eₖ‖ ≤ ‖L‖` for a continuous linear map `L` and a coordinate vector `eₖ`. -/
private theorem norm_apply_single_le_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec n →L[ℝ] F) (k : Fin n) : ‖L (EuclideanSpace.single k 1)‖ ≤ ‖L‖ :=
  (L.le_opNorm _).trans_eq (by simp)

/-- The coordinates `cᵢ` of the acceleration of a smooth flow are smooth. -/
private theorem contDiff_acceleration_apply {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (i : Fin n) : ContDiff ℝ ∞ fun x => acceleration b x i :=
  (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp (contDiff_acceleration hb)

/-- The coordinates `cᵢ` of the acceleration of a periodic flow are periodic. -/
private theorem isPeriodic_acceleration_apply {b : Vec n → Vec n} (hb_per : IsPeriodic b)
    (i : Fin n) : IsPeriodic fun x => acceleration b x i := fun z x => by
  simp only [hb_per.isPeriodic_acceleration z x]

/-- The strain-rate entries of a smooth flow are smooth. -/
private theorem contDiff_strainRate {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    ContDiff ℝ ∞ fun x => strainRate b x i j := by
  have hJ (k l : Fin n) : ContDiff ℝ ∞ fun x => jacobianEntry b x k l :=
    (EuclideanSpace.proj k : Vec n →L[ℝ] ℝ).contDiff.comp
      ((contDiff_infty_iff_fderiv.1 hb).2.clm_apply contDiff_const)
  exact ((hJ i j).add (hJ j i)).div_const 2

/-- The strain-rate entries of a periodic flow are periodic. -/
private theorem isPeriodic_strainRate {b : Vec n → Vec n} (hb_per : IsPeriodic b) (i j : Fin n) :
    IsPeriodic fun x => strainRate b x i j := fun z x => by
  show (fderiv ℝ b (x + latticeVec z) (EuclideanSpace.single j 1) i +
      fderiv ℝ b (x + latticeVec z) (EuclideanSpace.single i 1) j) / 2 =
    (fderiv ℝ b x (EuclideanSpace.single j 1) i + fderiv ℝ b x (EuclideanSpace.single i 1) j) / 2
  rw [isPeriodic_fderiv hb_per z x]

/-! ### Bounded coefficients -/

/-- A finite family of bounded functions has a common nonnegative bound. -/
private theorem exists_forall_norm_le_of_fintype {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] {g : ι → Vec n → F} (h : ∀ k, ∃ C, ∀ x, ‖g k x‖ ≤ C) :
    ∃ C, 0 ≤ C ∧ ∀ k x, ‖g k x‖ ≤ C := by
  choose C hC using h
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun k x => ?_⟩
  exact (hC k x).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))

/-- The coefficients are bounded: there is `M ≥ 0` with `|b| ≤ M`, `|D b| ≤ M`, `|c| ≤ M`,
`|D cᵢ| ≤ M` and `|D Sᵢⱼ| ≤ M` everywhere, where `c = (D b) b` and `S` is the strain rate. -/
private theorem exists_coeff_bounds {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖b x‖ ≤ M ∧ ‖fderiv ℝ b x‖ ≤ M ∧ ‖acceleration b x‖ ≤ M ∧
      (∀ i, ‖fderiv ℝ (fun x' => acceleration b x' i) x‖ ≤ M) ∧
        ∀ i j, ‖fderiv ℝ (fun x' => strainRate b x' i j) x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hb_per.exists_norm_le hb.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (isPeriodic_fderiv hb_per).exists_norm_le (hb.continuous_fderiv (by simp))
  obtain ⟨M₂, hM₂⟩ :=
    hb_per.isPeriodic_acceleration.exists_norm_le (contDiff_acceleration hb).continuous
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_forall_norm_le_of_fintype
    (g := fun i : Fin n => fderiv ℝ (fun x' => acceleration b x' i)) fun i =>
      (isPeriodic_fderiv (isPeriodic_acceleration_apply hb_per i)).exists_norm_le
        ((contDiff_acceleration_apply hb i).continuous_fderiv (by simp))
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_forall_norm_le_of_fintype
    (g := fun p : Fin n × Fin n => fderiv ℝ (fun x' => strainRate b x' p.1 p.2)) fun p =>
      (isPeriodic_fderiv (isPeriodic_strainRate hb_per p.1 p.2)).exists_norm_le
        ((contDiff_strainRate hb p.1 p.2).continuous_fderiv (by simp))
  have h₀ := abs_nonneg M₀
  have h₁ := abs_nonneg M₁
  have h₂ := abs_nonneg M₂
  refine ⟨|M₀| + |M₁| + |M₂| + M₃ + M₄, by positivity,
    fun x => ⟨?_, ?_, ?_, fun i => ?_, fun i j => ?_⟩⟩
  · linarith [hM₀ x, le_abs_self M₀]
  · linarith [hM₁ x, le_abs_self M₁]
  · linarith [hM₂ x, le_abs_self M₂]
  · exact (hM₃ i x).trans (by linarith)
  · exact (hM₄ (i, j) x).trans (by linarith)

/-- `|∂ⱼbᵢ(x)| ≤ M` when `‖D b(x)‖ ≤ M`. -/
private theorem abs_jacobianEntry_le {b : Vec n → Vec n} {x : Vec n} {M : ℝ}
    (h : ‖fderiv ℝ b x‖ ≤ M) (i j : Fin n) : |jacobianEntry b x i j| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (fderiv ℝ b x (EuclideanSpace.single j 1)) i).trans
    ((norm_apply_single_le_norm _ j).trans h)

/-- `|Sᵢⱼ(x)| ≤ M` when `‖D b(x)‖ ≤ M`. -/
private theorem abs_strainRate_le {b : Vec n → Vec n} {x : Vec n} {M : ℝ}
    (h : ‖fderiv ℝ b x‖ ≤ M) (i j : Fin n) : |strainRate b x i j| ≤ M := by
  have h₁ := abs_le.1 (abs_jacobianEntry_le h i j)
  have h₂ := abs_le.1 (abs_jacobianEntry_le h j i)
  show |(jacobianEntry b x i j + jacobianEntry b x j i) / 2| ≤ M
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-! ### Real inequalities -/

/-- `(a + e)² ≤ 2a² + 4K²s² + 4K²t²` when `|e| ≤ K (s + |t|)`. -/
private theorem add_sq_le_of_abs_le {a e K s t : ℝ} (he : |e| ≤ K * (s + |t|)) :
    (a + e) ^ 2 ≤ 2 * a ^ 2 + 4 * K ^ 2 * s ^ 2 + 4 * K ^ 2 * t ^ 2 := by
  have h₁ : e ^ 2 ≤ (K * (s + |t|)) ^ 2 := by
    rw [← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [← sq_abs t]
  linear_combination 2 * h₁ + sq_nonneg (a - e) +
    2 * mul_nonneg (sq_nonneg K) (sq_nonneg (s - |t|))

/-- The arithmetic of `#advective-derivative` (l.3528–3534): from
`IL ≤ 3ε² ID + 3ε² IP + 3M² IG`, `ε ID ≤ C₃/ε`, `IP ≤ C_P (IF + IG + IU)`, `ε IF ≤ C_S`,
`IG, IU ≤ C_B` and `0 < ε ≤ 1`, `IL ≤ 3C₃ + 3C_P (C_S + 2C_B) + 3M² C_B`. -/
private theorem arith_advective {ε IL ID IP IF IG IU C₃ CS CP CB M : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hCS : 0 ≤ CS) (hCP : 0 ≤ CP) (hG0 : 0 ≤ IG) (hU0 : 0 ≤ IU)
    (hI : IL ≤ 3 * ε ^ 2 * ID + 3 * ε ^ 2 * IP + 3 * M ^ 2 * IG) (hD : ε * ID ≤ C₃ / ε)
    (hP : IP ≤ CP * (IF + IG + IU)) (hF : ε * IF ≤ CS) (hG : IG ≤ CB) (hU : IU ≤ CB) :
    IL ≤ 3 * C₃ + 3 * CP * (CS + CB + CB) + 3 * M ^ 2 * CB := by
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have k₁ : ε * (ε * ID) ≤ C₃ := by
    have h := mul_le_mul_of_nonneg_left hD hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h
  have k₂ := mul_le_mul_of_nonneg_left hP (sq_nonneg ε)
  have k₃ := mul_le_mul_of_nonneg_left hF hε.le
  have k₄ := mul_le_of_le_one_left hCS hε1
  have k₅ := mul_le_of_le_one_left hG0 hε2
  have k₆ := mul_le_of_le_one_left hU0 hε2
  have k₇ : CP * (ε * (ε * IF) + ε ^ 2 * IG + ε ^ 2 * IU) ≤ CP * (CS + CB + CB) :=
    mul_le_mul_of_nonneg_left (by linarith) hCP
  have k₈ := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 3 * M ^ 2)
  linarith

/-- `|∑ₘ fₘ| ≤ n B` when `|fₘ| ≤ B` for every `m`. -/
private theorem abs_sum_le_mul {f : Fin n → ℝ} {B : ℝ} (h : ∀ m, |f m| ≤ B) :
    |∑ m, f m| ≤ n * B :=
  calc |∑ m, f m| ≤ ∑ m, |f m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin n, B := Finset.sum_le_sum fun m _ => h m
    _ = n * B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Integrals over the cell -/

/-- Integrating `F² ≤ a₁ g₁ + a₂ g₂ + a₃ g₃` over the cell, for continuous `g₁`, `g₂` and `g₃`.
No integrability of `F²` is needed: `F² ≥ 0` (`integral_mono_of_nonneg`). -/
private theorem integral_sq_le_add_add {F g₁ g₂ g₃ : Vec n → ℝ} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (h₃ : Continuous g₃) {a₁ a₂ a₃ : ℝ}
    (hle : ∀ x, F x ^ 2 ≤ a₁ * g₁ x + a₂ * g₂ x + a₃ * g₃ x) :
    ∫ x, F x ^ 2 ∂torusVolume ≤ a₁ * ∫ x, g₁ x ∂torusVolume + a₂ * ∫ x, g₂ x ∂torusVolume +
      a₃ * ∫ x, g₃ x ∂torusVolume := by
  have c₁ : Continuous fun x => a₁ * g₁ x := continuous_const.fun_mul h₁
  have c₂ : Continuous fun x => a₂ * g₂ x := continuous_const.fun_mul h₂
  have c₃ : Continuous fun x => a₃ * g₃ x := continuous_const.fun_mul h₃
  calc ∫ x, F x ^ 2 ∂torusVolume ≤ ∫ x, (a₁ * g₁ x + a₂ * g₂ x + a₃ * g₃ x) ∂torusVolume :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (F x))
          (integrable_torusVolume_of_continuous ((c₁.fun_add c₂).fun_add c₃))
          (Filter.Eventually.of_forall hle)
    _ = _ := by
        rw [integral_add (integrable_torusVolume_of_continuous (c₁.fun_add c₂))
            (integrable_torusVolume_of_continuous c₃),
          integral_add (integrable_torusVolume_of_continuous c₁)
            (integrable_torusVolume_of_continuous c₂),
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- Integrating `F² ≤ a (g₁ + g₂ + g₃)` over the cell, for continuous `g₁`, `g₂` and `g₃`. -/
private theorem integral_sq_le_mul_add_add {F g₁ g₂ g₃ : Vec n → ℝ} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (h₃ : Continuous g₃) {a : ℝ}
    (hle : ∀ x, F x ^ 2 ≤ a * (g₁ x + g₂ x + g₃ x)) :
    ∫ x, F x ^ 2 ∂torusVolume ≤ a * (∫ x, g₁ x ∂torusVolume + ∫ x, g₂ x ∂torusVolume +
      ∫ x, g₃ x ∂torusVolume) := by
  have h := integral_sq_le_add_add h₁ h₂ h₃ (a₁ := a) (a₂ := a) (a₃ := a) fun x =>
    (hle x).trans_eq (by ring)
  linarith

/-- The bounds of `thm:stationary-bounds` used here: `∫ |∇ₓu|² ≤ C` (`eq:u-H1`) and `∫ u² ≤ C`
(from `0 < u ≤ C_b`, `eq:u-uniform-positive`), for every `ε > 0`. -/
private theorem exists_integral_norm_gradient_sq_le_and_integral_sq_le (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∫ x, ‖∇ u x‖ ^ 2 ∂torusVolume ≤ C ∧ ∫ x, u x ^ 2 ∂torusVolume ≤ C := by
  obtain ⟨C₀, -, hle⟩ := exists_forall_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  obtain ⟨C₁, hC₁⟩ :=
    exists_torusL2Norm_gradient_le_of_isCorrectedStationaryDensity hn hb hb_per hb_div
  refine ⟨(C₁ : ℝ) ^ 2 + C₀ ^ 2, by positivity, fun ε hε u hu => ⟨?_, ?_⟩⟩
  · have h := integral_norm_sq_le_of_torusL2Norm_le
      (continuous_gradient (contDiff_infty.1 hu.1 1)) C₁.coe_nonneg
      ((hC₁ ε hε u hu).trans_eq ENNReal.ofReal_coe_nnreal.symm)
    linarith [sq_nonneg C₀]
  · have hint : ∫ x, u x ^ 2 ∂torusVolume ≤ ∫ _x, C₀ ^ 2 ∂torusVolume :=
      integral_mono (integrable_torusVolume_of_continuous (hu.1.continuous.fun_pow 2))
        (integrable_const (C₀ ^ 2)) fun x =>
          pow_le_pow_left₀ (hu.pos hb hb_per hε x).le (hle ε hε u hu x) 2
    have hvol : (torusVolume : Measure (Vec n)).real Set.univ = 1 := by
      rw [measureReal_restrict_apply_univ, measureReal_def, volume_unitCube, ENNReal.toReal_one]
    rw [integral_const, hvol, one_smul] at hint
    linarith [sq_nonneg (C₁ : ℝ)]

/-! ### The advective derivative -/

/-- `(b·∇ₓ)αᵢ = b·∇ₓ∂ᵢu + u (b·∇ₓcᵢ) + cᵢ (b·∇ₓu)` with `α = ∇ₓu + c u` (l.3490–3499), the
product rule for `αᵢ = ∂ᵢu + u cᵢ`. -/
private theorem inner_gradient_coord_eq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    {u : Vec n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) (x : Vec n) :
    ⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫ =
      ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫ +
        (u x * fderiv ℝ (fun x' => acceleration b x' i) x (b x) +
          acceleration b x i * fderiv ℝ u x (b x)) := by
  have hfun : (fun x' => (∇ u x' + u x' • acceleration b x') i) =
      fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1) + u x' * acceleration b x' i := by
    funext x'
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      gradient_apply]
  have h₁ : DifferentiableAt ℝ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x :=
    ((contDiff_infty_iff_fderiv.1 hu).2.clm_apply contDiff_const).differentiable (by simp) x
  have h₂ : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have h₃ : DifferentiableAt ℝ (fun x' => acceleration b x' i) x :=
    (contDiff_acceleration_apply hb i).differentiable (by simp) x
  rw [hfun, inner_gradient_eq_fderiv, inner_gradient_eq_fderiv,
    fderiv_fun_add h₁ (h₂.fun_mul h₃), fderiv_fun_mul h₂ h₃]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- The last two terms of `(b·∇ₓ)αᵢ` are bounded by `C (|∇ₓu| + |u|)` at every point
(l.3490–3500): `b`, `c` and `D c` are bounded. -/
private theorem exists_abs_inner_gradient_coord_sub_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Vec n → ℝ, ContDiff ℝ ∞ u → ∀ (i : Fin n) (x : Vec n),
      |⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫ -
          ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫| ≤
        K * (‖∇ u x‖ + |u x|) := by
  obtain ⟨M, hM, hMb⟩ := exists_coeff_bounds hb hb_per
  refine ⟨M ^ 2, sq_nonneg M, fun u hu i x => ?_⟩
  obtain ⟨hb0, -, hc0, hc1, -⟩ := hMb x
  rw [inner_gradient_coord_eq hb hu i x, add_sub_cancel_left]
  have h₁ : |fderiv ℝ (fun x' => acceleration b x' i) x (b x)| ≤ M * M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ _ x).le_opNorm (b x)).trans (mul_le_mul (hc1 i) hb0 (norm_nonneg _) hM)
  have h₂ : |acceleration b x i| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans hc0
  have h₃ : |fderiv ℝ u x (b x)| ≤ M * ‖∇ u x‖ := by
    rw [← inner_gradient_eq_fderiv]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb0 (norm_nonneg _))
  calc |u x * fderiv ℝ (fun x' => acceleration b x' i) x (b x) +
        acceleration b x i * fderiv ℝ u x (b x)|
      ≤ |u x| * |fderiv ℝ (fun x' => acceleration b x' i) x (b x)| +
          |acceleration b x i| * |fderiv ℝ u x (b x)| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |u x| * (M * M) + M * (M * ‖∇ u x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
          (mul_le_mul h₂ h₃ (abs_nonneg _) hM)
    _ = M ^ 2 * (‖∇ u x‖ + |u x|) := by ring

/-- `‖b·∇ₓ∂ᵢu‖²_{L²} ≤ C` (l.3501–3534): by the differentiated equation
`b·∇ₓ∂ᵢu = εΔₓ∂ᵢu + ε∂ᵢ∇ₓ·(cu) − (∂ᵢb)·∇ₓu`, Steps 2 and 1 of `lem:stationary-H3-estimate`,
`thm:stationary-bounds` and `ε ≤ 1`. -/
private theorem exists_integral_inner_gradient_fderiv_single_sq_le (hn : 2 ≤ n)
    {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u → ∀ i : Fin n,
        ∫ x, ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫ ^ 2
          ∂torusVolume ≤ C := by
  obtain ⟨C₃, hC₃, h₃⟩ := exists_integral_sum_sq_third_partials_le_div_sq hn hb hb_per hb_div
  obtain ⟨CS, hCS, hS⟩ := exists_mul_integral_sum_sq_second_partials_le hn hb hb_per hb_div
  obtain ⟨CP, hCP, hP⟩ := exists_partial_divergence_smul_acceleration_sq_le hb hb_per
  obtain ⟨CB, hCB, hB⟩ :=
    exists_integral_norm_gradient_sq_le_and_integral_sq_le hn hb hb_per hb_div
  obtain ⟨M, hM, hMb⟩ := exists_coeff_bounds hb hb_per
  refine ⟨3 * C₃ + 3 * CP * (CS + CB + CB) + 3 * M ^ 2 * CB, by positivity,
    fun ε hε hε1 u hu i => ?_⟩
  obtain ⟨hG, hU⟩ := hB ε hε u hu
  have hD := (h₃ ε hε hε1 u hu).1 i
  have hF := (hS ε hε hε1 u hu).2
  have hus : ContDiff ℝ ∞ u := hu.1
  have hu1 : ContDiff ℝ 1 u := contDiff_infty.1 hus 1
  have hu2 : ContDiff ℝ 2 u := contDiff_infty.1 hus 2
  have hui : ContDiff ℝ ∞ fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1) :=
    (contDiff_infty_iff_fderiv.1 hus).2.clm_apply contDiff_const
  have hdiv : ContDiff ℝ ∞ fun x' => divergence (fun x'' => u x'' • acceleration b x'') x' :=
    contDiff_divergence_of_contDiff (hus.smul (contDiff_acceleration hb))
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hus).2).2.continuous
  -- the continuous integrands
  have cΔ : Continuous fun x =>
      Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x ^ 2 :=
    (continuous_laplacian_of_contDiff_two (contDiff_infty.1 hui 2)).fun_pow 2
  have cP : Continuous fun x => fderiv ℝ
      (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
        (EuclideanSpace.single i 1) ^ 2 :=
    ((hdiv.continuous_fderiv (by simp)).clm_apply continuous_const).fun_pow 2
  have cG : Continuous fun x => ‖∇ u x‖ ^ 2 := (continuous_gradient hu1).norm.fun_pow 2
  have cU : Continuous fun x => u x ^ 2 := hus.continuous.fun_pow 2
  have cF : Continuous fun x => ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hD2.clm_apply continuous_const).clm_apply continuous_const).fun_pow 2
  -- the differentiated equation (l.3518–3527), squared: `(a + b − d)² ≤ 3 (a² + b² + d²)`,
  -- and `|∂ᵢb| ≤ M`
  have hpt : ∀ x, ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫ ^ 2 ≤
      3 * ε ^ 2 * Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x ^ 2 +
        3 * ε ^ 2 * fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x')
          x (EuclideanSpace.single i 1) ^ 2 + 3 * M ^ 2 * ‖∇ u x‖ ^ 2 := fun x => by
    have hQ : ⟪fderiv ℝ b x (EuclideanSpace.single i 1), ∇ u x⟫ ^ 2 ≤ M ^ 2 * ‖∇ u x‖ ^ 2 := by
      have h := (abs_real_inner_le_norm (fderiv ℝ b x (EuclideanSpace.single i 1)) (∇ u x)).trans
        (mul_le_mul_of_nonneg_right ((norm_apply_single_le_norm _ i).trans (hMb x).2.1)
          (norm_nonneg (∇ u x)))
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [hu.inner_gradient_partial_eq hb hb_div i x]
    linear_combination 3 * hQ + sq_nonneg
      (ε * Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x -
        ε * fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x') x
          (EuclideanSpace.single i 1)) +
      sq_nonneg (ε * Δ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x +
        ⟪fderiv ℝ b x (EuclideanSpace.single i 1), ∇ u x⟫) +
      sq_nonneg (ε * fderiv ℝ (fun x' => divergence (fun x'' => u x'' • acceleration b x'') x')
          x (EuclideanSpace.single i 1) + ⟪fderiv ℝ b x (EuclideanSpace.single i 1), ∇ u x⟫)
  have hI := integral_sq_le_add_add cΔ cP cG hpt
  -- `‖∂ᵢ∇ₓ·(cu)‖² ≤ C (‖D²ₓu‖² + ‖∇ₓu‖² + ‖u‖²)` (l.3528–3529)
  have hPP := integral_sq_le_mul_add_add cF cG cU (hP u hu2 i)
  -- collect the bounds, with `ε ≤ 1`
  exact arith_advective hε hε1 hCS hCP (integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _) hI hD hPP hF hG hU

/-- **The advective derivative** (graph node
`lem:stationary-residual-first-moment#advective-derivative`, l.3490–3534): for `n ≥ 2` there is
`C_b ≥ 0`, depending only on `n` and `b`, such that for every `0 < ε ≤ 1`, the normalized smooth
solution `u` of `eq:stationary-approx` and every `i`, `‖b·∇ₓ∂ᵢu‖²_{L²} ≤ C_b` and
`‖(b·∇ₓ)αᵢ‖²_{L²} ≤ C_b`, where `α = ∇ₓu + c u`. -/
theorem exists_integral_inner_gradient_partial_sq_le (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u → ∀ i : Fin n,
        ∫ x, ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫ ^ 2
            ∂torusVolume ≤ C ∧
          ∫ x, ⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫ ^ 2
            ∂torusVolume ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_inner_gradient_fderiv_single_sq_le hn hb hb_per hb_div
  obtain ⟨K, -, hKb⟩ := exists_abs_inner_gradient_coord_sub_le hb hb_per
  obtain ⟨CB, hCB, hB⟩ :=
    exists_integral_norm_gradient_sq_le_and_integral_sq_le hn hb hb_per hb_div
  have hKCB : 0 ≤ 8 * K ^ 2 * CB := by positivity
  refine ⟨2 * C₁ + 8 * K ^ 2 * CB, by positivity, fun ε hε hε1 u hu i => ⟨?_, ?_⟩⟩
  · linarith [h₁ ε hε hε1 u hu i]
  obtain ⟨hG, hU⟩ := hB ε hε u hu
  have hus : ContDiff ℝ ∞ u := hu.1
  have hui : ContDiff ℝ ∞ fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1) :=
    (contDiff_infty_iff_fderiv.1 hus).2.clm_apply contDiff_const
  have cL : Continuous fun x =>
      ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫ ^ 2 :=
    (hb.continuous.inner (continuous_gradient (contDiff_infty.1 hui 1))).fun_pow 2
  have cG : Continuous fun x => ‖∇ u x‖ ^ 2 :=
    (continuous_gradient (contDiff_infty.1 hus 1)).norm.fun_pow 2
  have cU : Continuous fun x => u x ^ 2 := hus.continuous.fun_pow 2
  -- `(b·∇ₓ)αᵢ = b·∇ₓ∂ᵢu + e` with `|e| ≤ K (|∇ₓu| + |u|)` (l.3490–3500)
  have hpt : ∀ x, ⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫ ^ 2 ≤
      2 * ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫ ^ 2 +
        4 * K ^ 2 * ‖∇ u x‖ ^ 2 + 4 * K ^ 2 * u x ^ 2 := fun x => by
    have h := add_sq_le_of_abs_le
      (a := ⟪b x, ∇ (fun x' => fderiv ℝ u x' (EuclideanSpace.single i 1)) x⟫) (hKb u hus i x)
    rwa [add_sub_cancel] at h
  have hI := integral_sq_le_add_add cL cG cU hpt
  have k₁ := h₁ ε hε hε1 u hu i
  have k₂ := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)
  have k₃ := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)
  linarith

/-! ### The first moment -/

/-- The last two terms of `eq:first-moment-Tg-formula`, `Σₘ ∂ₘ(u Sᵢₘ) + Σₘ Aᵢₘ αₘ`, are bounded by
`C (|∇ₓu| + |u|)` at every point (l.3487–3489): `S`, `D S`, `A = D b` and `c` are bounded. -/
private theorem exists_abs_sum_moment_terms_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Vec n → ℝ, ContDiff ℝ ∞ u → ∀ (i : Fin n) (x : Vec n),
      |∑ m, fderiv ℝ (fun x' => u x' * strainRate b x' i m) x (EuclideanSpace.single m 1) +
          ∑ m, jacobianEntry b x i m * (∇ u x + u x • acceleration b x) m| ≤
        K * (‖∇ u x‖ + |u x|) := by
  obtain ⟨M, hM, hMb⟩ := exists_coeff_bounds hb hb_per
  refine ⟨n * (2 * M + M ^ 2), by positivity, fun u hu i x => ?_⟩
  obtain ⟨-, hb1, hc0, -, hs1⟩ := hMb x
  have hux : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  -- `∂ₘ(u Sᵢₘ) = Sᵢₘ ∂ₘu + u ∂ₘSᵢₘ`
  have h₂ : ∀ m, |fderiv ℝ (fun x' => u x' * strainRate b x' i m) x
      (EuclideanSpace.single m 1)| ≤ M * (‖∇ u x‖ + |u x|) := fun m => by
    have hsx : DifferentiableAt ℝ (fun x' => strainRate b x' i m) x :=
      (contDiff_strainRate hb i m).differentiable (by simp) x
    have k₁ : |fderiv ℝ (fun x' => strainRate b x' i m) x (EuclideanSpace.single m 1)| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (norm_apply_single_le_norm _ m).trans (hs1 i m)
    have k₂ := abs_strainRate_le hb1 i m
    have k₃ := abs_fderiv_single_le_norm_gradient u x m
    rw [fderiv_fun_mul hux hsx]
    simp only [add_apply, smul_apply, smul_eq_mul]
    calc |u x * fderiv ℝ (fun x' => strainRate b x' i m) x (EuclideanSpace.single m 1) +
          strainRate b x i m * fderiv ℝ u x (EuclideanSpace.single m 1)|
        ≤ |u x| * |fderiv ℝ (fun x' => strainRate b x' i m) x (EuclideanSpace.single m 1)| +
            |strainRate b x i m| * |fderiv ℝ u x (EuclideanSpace.single m 1)| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |u x| * M + M * ‖∇ u x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left k₁ (abs_nonneg _))
            (mul_le_mul k₂ k₃ (abs_nonneg _) hM)
      _ = M * (‖∇ u x‖ + |u x|) := by ring
  -- `|Aᵢₘ αₘ| ≤ |D b| (|∇ₓu| + |c| |u|)`
  have h₃ : ∀ m, |jacobianEntry b x i m * (∇ u x + u x • acceleration b x) m| ≤
      (M + M ^ 2) * (‖∇ u x‖ + |u x|) := fun m => by
    have k₁ := abs_jacobianEntry_le hb1 i m
    have k₂ : |(∇ u x + u x • acceleration b x) m| ≤ ‖∇ u x‖ + M * |u x| := by
      rw [← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ m).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm M]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc0 (abs_nonneg _))
    rw [abs_mul]
    calc |jacobianEntry b x i m| * |(∇ u x + u x • acceleration b x) m|
        ≤ M * (‖∇ u x‖ + M * |u x|) := mul_le_mul k₁ k₂ (abs_nonneg _) hM
      _ ≤ (M + M ^ 2) * (‖∇ u x‖ + |u x|) := by
          linear_combination mul_nonneg hM (abs_nonneg (u x)) +
            mul_nonneg (sq_nonneg M) (norm_nonneg (∇ u x))
  calc _ ≤ |∑ m, fderiv ℝ (fun x' => u x' * strainRate b x' i m) x
          (EuclideanSpace.single m 1)| +
        |∑ m, jacobianEntry b x i m * (∇ u x + u x • acceleration b x) m| := abs_add_le _ _
    _ ≤ n * (M * (‖∇ u x‖ + |u x|)) + n * ((M + M ^ 2) * (‖∇ u x‖ + |u x|)) :=
        add_le_add (abs_sum_le_mul h₂) (abs_sum_le_mul h₃)
    _ = n * (2 * M + M ^ 2) * (‖∇ u x‖ + |u x|) := by ring

/-- **The first moment of the residual** `lem:stationary-residual-first-moment`
(`eq:stationary-residual-first-moment`, l.3451–3462, proof l.3464–3537): for `n ≥ 2` there is
`C_b ≥ 0`, depending only on `n` and `b`, such that for every `0 < ε ≤ 1` the residual `R_u^ε` of
the normalized smooth solution `u` of `eq:stationary-approx` satisfies
`‖∫ y R_u^ε M dy‖²_{L²} ≤ C_b`, the square of `‖∫ y R_u^ε M dy‖_{L²} ≤ C_b`. -/
theorem exists_sum_integral_maxwellianProjection_coord_mul_stationaryResidual_sq_le
    (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b)
    (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
        ∑ i, ∫ x, maxwellianProjection (fun q => q.2 i * stationaryResidual b u q) x ^ 2
          ∂torusVolume ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_inner_gradient_partial_sq_le hn hb hb_per hb_div
  obtain ⟨K, -, hKb⟩ := exists_abs_sum_moment_terms_le hb hb_per
  obtain ⟨CB, hCB, hB⟩ :=
    exists_integral_norm_gradient_sq_le_and_integral_sq_le hn hb hb_per hb_div
  refine ⟨n * (2 * C₁ + 8 * K ^ 2 * CB), by positivity, fun ε hε hε1 u hu => ?_⟩
  obtain ⟨hG, hU⟩ := hB ε hε u hu
  have hus : ContDiff ℝ ∞ u := hu.1
  have cG : Continuous fun x => ‖∇ u x‖ ^ 2 :=
    (continuous_gradient (contDiff_infty.1 hus 1)).norm.fun_pow 2
  have cU : Continuous fun x => u x ^ 2 := hus.continuous.fun_pow 2
  have hbound : ∀ i : Fin n, ∫ x, maxwellianProjection
      (fun q => q.2 i * stationaryResidual b u q) x ^ 2 ∂torusVolume ≤
        2 * C₁ + 8 * K ^ 2 * CB := fun i => by
    have hα : ContDiff ℝ ∞ fun x' => (∇ u x' + u x' • acceleration b x') i :=
      (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.comp
        ((contDiff_gradient hus).add (hus.smul (contDiff_acceleration hb)))
    have cL : Continuous fun x =>
        ⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫ ^ 2 :=
      (hb.continuous.inner (continuous_gradient (contDiff_infty.1 hα 1))).fun_pow 2
    -- `eq:first-moment-Tg-formula` (l.3465–3485), squared
    have hpt : ∀ x, maxwellianProjection (fun q => q.2 i * stationaryResidual b u q) x ^ 2 ≤
        2 * ⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫ ^ 2 +
          4 * K ^ 2 * ‖∇ u x‖ ^ 2 + 4 * K ^ 2 * u x ^ 2 := fun x => by
      rw [maxwellianProjection_coord_mul_stationaryResidual hb hus i x,
        maxwellianProjection_coord_mul_transportOperator_kineticCorrector hb hb_per hb_div hus
          hu.2.1 i x]
      exact (le_of_eq (by ring)).trans (add_sq_le_of_abs_le
        (a := ⟪b x, ∇ (fun x' => (∇ u x' + u x' • acceleration b x') i) x⟫) (hKb u hus i x))
    have hI := integral_sq_le_add_add cL cG cU hpt
    have k₁ := (h₁ ε hε hε1 u hu i).2
    have k₂ := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)
    have k₃ := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)
    linarith
  calc ∑ i, ∫ x, maxwellianProjection (fun q => q.2 i * stationaryResidual b u q) x ^ 2
        ∂torusVolume ≤ ∑ _i : Fin n, (2 * C₁ + 8 * K ^ 2 * CB) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = n * (2 * C₁ + 8 * K ^ 2 * CB) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end StationaryKFP
