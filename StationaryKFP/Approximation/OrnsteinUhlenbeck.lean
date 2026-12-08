/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import StationaryKFP.Gaussian.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Ornstein–Uhlenbeck identities

Identities for the Ornstein–Uhlenbeck operator `L = Δ_y − y·∇_y` of `main-ndim-projection.tex`
(commit `1f1676f`, l.1082–1086), in the centered variables `(x, y)`:

- graph node `eq:hermite-1` (l.1332–1336): the first-degree Hermite polynomials are
  eigenfunctions, `L yᵢ = −yᵢ` (`ornsteinUhlenbeck_coord`);
- graph node `eq:hermite-2` (l.1337–1341): so are the second-degree ones,
  `L(yᵢyⱼ − δᵢⱼ) = −2(yᵢyⱼ − δᵢⱼ)` (`ornsteinUhlenbeck_hermiteQuadratic`);
- graph node `eq:phi#gaussian-conjugation` (l.1154–1159): Gaussian conjugation of the velocity
  Fokker–Planck operator, `M⁻¹[∇_v·((b − v)Mφ) − Δ_v(Mφ)] = −Lφ` at `y = v − b(x)`
  (`maxwellian_inv_mul_velocity_part`).

The source calls the last identity "direct Gaussian conjugation" and gives no further proof. We
compute it with the product rule for the Laplacian,
`Δ(Mg) = (ΔM) g + 2 ∑ᵢ ∂ᵢM ∂ᵢg + M Δg`, the translation invariance of `Δ`, and `∇M = −yM`,
`ΔM = (|y|² − n) M`. The two Hermite identities use the same product rule.
-/

public section

open scoped Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Calculus helpers -/

/-- The coordinate `y ↦ yᵢ` is differentiable, with derivative the coordinate projection. -/
private theorem hasFDerivAt_coord (i : Fin n) (y : Vec n) :
    HasFDerivAt (fun y : Vec n => y i) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) y :=
  PiLp.hasFDerivAt_apply 2 y i

/-- The derivative of the coordinate `y ↦ yᵢ` is the constant coordinate projection. -/
private theorem fderiv_coord (i : Fin n) :
    fderiv ℝ (fun y : Vec n => y i) = fun _ => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i :=
  funext fun y => (hasFDerivAt_coord i y).fderiv

/-- The coordinate `y ↦ yᵢ` is of class `C²`. -/
private theorem contDiff_coord (i : Fin n) : ContDiff ℝ 2 (fun y : Vec n => y i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff

/-- The coordinate `y ↦ yᵢ` is harmonic. -/
private theorem laplacian_coord (i : Fin n) (y : Vec n) : Δ (fun y : Vec n => y i) y = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply, fderiv_coord]

/-- The Laplacian commutes with translations. -/
private theorem laplacian_comp_sub_const (f : Vec n → ℝ) (a x : Vec n) :
    Δ (fun z => f (z - a)) x = Δ f (x - a) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_comp_sub]

/-- Subtracting a constant does not change the Laplacian. -/
private theorem laplacian_sub_const (f : Vec n → ℝ) (c : ℝ) (x : Vec n) :
    Δ (fun y => f y - c) x = Δ f x := by
  have h : fderiv ℝ (fun y => f y - c) = fderiv ℝ f := funext fun y => fderiv_sub_const c
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_two_apply, h]

/-- The product rule for the Laplacian, `Δ(fg) = (Δf) g + 2 ∑ᵢ ∂ᵢf ∂ᵢg + f Δg`. -/
private theorem laplacian_mul {f g : Vec n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Vec n) :
    Δ (fun y => f y * g y) x = Δ f x * g x
      + 2 * ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ g x (EuclideanSpace.single i 1)
      + f x * Δ g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y => f y * g y) = fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    funext fun y => fderiv_fun_mul (hf1 y) (hg1 y)
  have hD2 := ((hf1 x).hasFDerivAt.fun_smul (hg2 x).hasFDerivAt).fun_add
    ((hg1 x).hasFDerivAt.fun_smul (hf2 x).hasFDerivAt)
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_two_apply]
  rw [hD, hD2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A linear functional on `ℝⁿ` in coordinates: `L w = ∑ᵢ wᵢ L eᵢ`. -/
private theorem continuousLinearMap_apply_eq_sum (L : Vec n →L[ℝ] ℝ) (w : Vec n) :
    L w = ∑ i, w i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
  simp [map_sum]

/-! ## Hermite eigenfunctions -/

/-- Graph node `eq:hermite-1` (`main-ndim-projection.tex` l.1332–1336): the coordinate `yᵢ` is
an eigenfunction of the Ornstein–Uhlenbeck operator, `L yᵢ = −yᵢ`. -/
theorem ornsteinUhlenbeck_coord (i : Fin n) (p : Vec n × Vec n) :
    ornsteinUhlenbeck (fun q => q.2 i) p = -p.2 i := by
  simp only [ornsteinUhlenbeck]
  rw [laplacian_coord, inner_gradient_right, (hasFDerivAt_coord i p.2).fderiv]
  simp

/-- Graph node `eq:hermite-2` (`main-ndim-projection.tex` l.1337–1341): the second-degree
Hermite polynomial `yᵢyⱼ − δᵢⱼ` is an eigenfunction of the Ornstein–Uhlenbeck operator,
`L(yᵢyⱼ − δᵢⱼ) = −2(yᵢyⱼ − δᵢⱼ)`. -/
theorem ornsteinUhlenbeck_hermiteQuadratic (i j : Fin n) (p : Vec n × Vec n) :
    ornsteinUhlenbeck (fun q => hermiteQuadratic q.2 i j) p = -2 * hermiteQuadratic p.2 i j := by
  simp only [ornsteinUhlenbeck, hermiteQuadratic]
  rw [laplacian_sub_const, inner_gradient_right, fderiv_sub_const,
    laplacian_mul (contDiff_coord i) (contDiff_coord j), laplacian_coord, laplacian_coord,
    fderiv_fun_mul (hasFDerivAt_coord i p.2).differentiableAt
      (hasFDerivAt_coord j p.2).differentiableAt,
    (hasFDerivAt_coord i p.2).fderiv, (hasFDerivAt_coord j p.2).fderiv]
  simp
  split_ifs <;> ring

/-! ## Gaussian conjugation -/

/-- Gaussian conjugation for a `C²` profile `g`, centered at `b₀`:
`M⁻¹[∇_v·((b₀ − v)M g) − Δ_v(M g)] = −(Δg − y·∇g)` with `M` and `g` evaluated at `y = v − b₀`. -/
private theorem maxwellian_inv_mul_velocity_part_aux (b₀ : Vec n) {g : Vec n → ℝ}
    (hg : ContDiff ℝ 2 g) (v : Vec n) :
    (maxwellian (v - b₀))⁻¹ *
        (divergence (fun v' => (maxwellian (v' - b₀) * g (v' - b₀)) • (b₀ - v')) v
          - Δ (fun v' => maxwellian (v' - b₀) * g (v' - b₀)) v) =
      -(Δ g (v - b₀) - ⟪v - b₀, ∇ g (v - b₀)⟫) := by
  have hM2 : ContDiff ℝ 2 (maxwellian : Vec n → ℝ) := contDiff_infty.1 contDiff_maxwellian 2
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  -- `∇M = −yM` and `ΔM = (|y|² − n) M`, in coordinates
  have hDM : ∀ i, fderiv ℝ maxwellian (v - b₀) (EuclideanSpace.single i 1) =
      -(maxwellian (v - b₀) * (v - b₀) i) := by
    intro i
    rw [(hasFDerivAt_maxwellian (v - b₀)).fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hΔM : Δ maxwellian (v - b₀) =
      ∑ i, (maxwellian (v - b₀) * ((v - b₀) i) ^ 2 - maxwellian (v - b₀)) := by
    have h := laplacian_maxwellian_shift b₀ v
    rwa [laplacian_comp_sub_const maxwellian b₀ v] at h
  -- the diffusion term
  have hlap : Δ (fun v' => maxwellian (v' - b₀) * g (v' - b₀)) v =
      (∑ i, (maxwellian (v - b₀) * ((v - b₀) i) ^ 2 - maxwellian (v - b₀))) * g (v - b₀)
        + 2 * ∑ i, -(maxwellian (v - b₀) * (v - b₀) i) *
            fderiv ℝ g (v - b₀) (EuclideanSpace.single i 1)
        + maxwellian (v - b₀) * Δ g (v - b₀) := by
    rw [laplacian_comp_sub_const (fun w => maxwellian w * g w) b₀ v, laplacian_mul hM2 hg, hΔM]
    simp only [hDM]
  -- the drift term
  have hgs : HasFDerivAt (fun v' => g (v' - b₀)) (fderiv ℝ g (v - b₀)) v := by
    have h := (hg1 (v - b₀)).hasFDerivAt.comp v (hasFDerivAt_sub_const (𝕜 := ℝ) b₀)
    rwa [ContinuousLinearMap.comp_id] at h
  have hρ : HasFDerivAt (fun v' => maxwellian (v' - b₀) * g (v' - b₀))
      (maxwellian (v - b₀) • fderiv ℝ g (v - b₀)
        + g (v - b₀) • (-(maxwellian (v - b₀)) • innerSL ℝ (v - b₀))) v :=
    (hasFDerivAt_maxwellian_shift b₀ v).fun_mul hgs
  have hF : HasFDerivAt (fun v' => (maxwellian (v' - b₀) * g (v' - b₀)) • (b₀ - v')) _ v :=
    hρ.fun_smul ((hasFDerivAt_id v).const_sub b₀)
  have hdiv : divergence (fun v' => (maxwellian (v' - b₀) * g (v' - b₀)) • (b₀ - v')) v =
      ∑ i, (maxwellian (v - b₀) * g (v - b₀) * ((v - b₀) i) ^ 2
        - maxwellian (v - b₀) * g (v - b₀)
        - maxwellian (v - b₀) *
            ((v - b₀) i * fderiv ℝ g (v - b₀) (EuclideanSpace.single i 1))) := by
    simp only [divergence]
    rw [hF.fderiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    ring
  -- `y·∇g` in coordinates
  have hexp : ⟪v - b₀, ∇ g (v - b₀)⟫ =
      ∑ i, (v - b₀) i * fderiv ℝ g (v - b₀) (EuclideanSpace.single i 1) := by
    rw [inner_gradient_right, conj_trivial, continuousLinearMap_apply_eq_sum]
  -- the terms without second derivatives of `g` combine to `M y·∇g`
  have hsum : ∑ i, (maxwellian (v - b₀) * g (v - b₀) * ((v - b₀) i) ^ 2
        - maxwellian (v - b₀) * g (v - b₀)
        - maxwellian (v - b₀) *
            ((v - b₀) i * fderiv ℝ g (v - b₀) (EuclideanSpace.single i 1)))
      - (∑ i, (maxwellian (v - b₀) * ((v - b₀) i) ^ 2 - maxwellian (v - b₀))) * g (v - b₀)
      - 2 * ∑ i, -(maxwellian (v - b₀) * (v - b₀) i) *
            fderiv ℝ g (v - b₀) (EuclideanSpace.single i 1)
      = maxwellian (v - b₀) *
          ∑ i, (v - b₀) i * fderiv ℝ g (v - b₀) (EuclideanSpace.single i 1) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdiv, hlap, hexp, inv_mul_eq_iff_eq_mul₀ (maxwellian_pos _).ne']
  linear_combination hsum

/-- Graph node `eq:phi#gaussian-conjugation` (`main-ndim-projection.tex` l.1154–1159): Gaussian
conjugation of the velocity Fokker–Planck operator. If `φ(x, ·)` is of class `C²`, then
`M⁻¹[∇_v·((b − v)Mφ) − Δ_v(Mφ)] = −Lφ`, where `M` and `φ` are evaluated at the centered velocity
`y = v − b(x)`. -/
theorem maxwellian_inv_mul_velocity_part (b : Vec n → Vec n) (φ : Vec n × Vec n → ℝ)
    (x v : Vec n) (hφ : ContDiff ℝ 2 fun y => φ (x, y)) :
    (maxwellian (v - b x))⁻¹ *
        (divergence (fun v' => (maxwellian (v' - b x) * φ (x, v' - b x)) • (b x - v')) v
          - Δ (fun v' => maxwellian (v' - b x) * φ (x, v' - b x)) v) =
      -ornsteinUhlenbeck φ (x, v - b x) :=
  maxwellian_inv_mul_velocity_part_aux (b x) hφ v

end StationaryKFP
