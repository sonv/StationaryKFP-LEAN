/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Kinetic.FluxDefect
public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.TransportIdentities
import StationaryKFP.Approximation.OrnsteinUhlenbeck
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.Moments
import StationaryKFP.Gaussian.IntegrationByParts
import StationaryKFP.Kinetic.FiberDomination
import StationaryKFP.Kinetic.ProjectionRegularity

/-!
# The first velocity moment of the error equation

Step 1 ("Moment identity") of the proof of `lem:stationary-flux-defect-estimate` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:stationary-flux-defect-estimate#moment-identity`, l.2841–2887). For `h ∈ 𝒮_M` and a source
`R` with `𝒯h − ε⁻¹ L h = −ε R` (the first equation of `eq:stationary-pair-hypotheses`,
l.2101–2108), with `q = Π h`, `r = (I − Π) h` and the flux defect
`𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)` of `eq:flux-defect` (l.2117–2125, `fluxDefect`):

- `maxwellianProjection_coord_mul_sub_maxwellianProjection`: `∫ yᵢ r M dy = ∫ yᵢ h M dy`, since
  `q` does not depend on `y` and `∫ yᵢ M dy = 0` (l.2842–2847);
- `maxwellianProjection_coord_mul_transportOperator_add_inv_mul`: the pairing of the equation
  with `yᵢ` in `L²(M dy)`, `∫ yᵢ 𝒯h M dy + ε⁻¹ ∫ yᵢ h M dy = −ε ∫ yᵢ R M dy`, by the symmetry
  of `L` and `L yᵢ = −yᵢ` (l.2848–2861);
- `maxwellianProjection_transportCoeff`: `Π𝓑 = c` for `𝓑 = (D_x b)(b + y)` (`eq:B-W-def`,
  l.1120–1124) and `c = (D_x b) b` (l.639), stated at l.2875;
- `maxwellianProjection_coord_mul_transportOperator_fun_fst`: `Π(yᵢ 𝒯a) = ∂ᵢa + cᵢ a` for a
  spatial density `a`, the identity `Π(y 𝒯q) = ∇ₓq + c q` of l.2873–2878;
- `fluxDefect_eq_neg_moment`: `eq:flux-defect-moment-identity` (l.2879–2887),
  `𝒟_ε = −ε ∫ y 𝒯r M dy − ε² ∫ y R M dy`.

The source derives `Π(y𝒯q) = ∇ₓq + cq` from `eq:T-first-moment` (l.1216–1222) with `f = q`: its
two terms are `∂ᵢq` and `cᵢq`, since `Π(yᵢ(b_j + y_j)) = δᵢⱼ` and `Π𝓑 = c` (l.2873–2875). We
compute it from the expanded form `eq:T-decomposition` (`transportOperator_eq_decomposition`,
l.1130–1137) instead, which holds without `∇ₓ·b = 0`. For `f = a(x)` it reads
`𝒯a = (b + y)·∇ₓa + W a`. Then `Π(yᵢ (b + y)·∇ₓa) = ∂ᵢa` by `Π(yᵢ(b_j + y_j)) = δᵢⱼ`, and
`Π(yᵢ W) = Π(yᵢ y_j 𝓑_j) = cᵢ` by the Gaussian moments of order two and three
(`ext:gaussian-moments`, l.1360–1366), since `𝓑 = c + (D_x b) y`. `Π𝓑 = c` itself is
`maxwellianProjection_transportCoeff`.

The pairings with `yᵢ` and the integrations by parts are justified as l.2135–2136 says ("Since
`h, R ∈ 𝒮_M`, all integrations by parts, `x`-differentiations, and polynomial velocity moment
pairings below are classical"): every derivative of a function of `𝒮_M` is dominated, uniformly in
the position, by a function with finite Gaussian moments of every order
(`MemSM.exists_iteratedFDeriv_le`), so all fiber integrals below converge at every `x`. The
source `R` needs no regularity: for `ε ≠ 0` the equation determines it.

Five of these fiber facts are public, as consumer API for the next steps of §5:
`integral_mul_maxwellian_smul_apply`, `integrable_coord_mul_fiber`,
`integrable_coord_mul_transportOperator`, `integrable_coord_mul_ornsteinUhlenbeck` and
`integral_coord_mul_ornsteinUhlenbeck`.
-/

public section

open MeasureTheory Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Integrability against the Gaussian -/

/-- A continuous function bounded by `C (1 + |y|)ᴺ G(y)` is integrable against `M`, when `G` has
finite Gaussian moments of every order. -/
private theorem integrable_mul_maxwellian_of_abs_le {G : Vec n → ℝ}
    (hG : ∀ N : ℕ, Integrable fun y => (1 + ‖y‖) ^ N * G y * maxwellian y)
    {φ : Vec n → ℝ} (hφ : Continuous φ) (C : ℝ) (N : ℕ)
    (hφG : ∀ y, |φ y| ≤ C * ((1 + ‖y‖) ^ N * G y)) :
    Integrable fun y => φ y * maxwellian y := by
  refine ((hG N).const_mul C).mono' (hφ.mul contDiff_maxwellian.continuous).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hM := (maxwellian_pos y).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
  calc |φ y| * maxwellian y ≤ C * ((1 + ‖y‖) ^ N * G y) * maxwellian y :=
        mul_le_mul_of_nonneg_right (hφG y) hM
    _ = C * ((1 + ‖y‖) ^ N * G y * maxwellian y) := by ring

/-- A continuous function of polynomial growth is integrable against `M`. -/
private theorem integrable_mul_maxwellian_of_abs_le_pow {φ : Vec n → ℝ} (hφ : Continuous φ)
    (C : ℝ) (N : ℕ) (hφC : ∀ y, |φ y| ≤ C * (1 + ‖y‖) ^ N) :
    Integrable fun y => φ y * maxwellian y :=
  integrable_mul_maxwellian_of_abs_le (G := fun _ => 1)
    (fun N => by simpa only [mul_one] using integrable_one_add_norm_pow_mul_maxwellian (n := n) N)
    hφ C N fun y => by simpa only [mul_one] using hφC y

/-- `|yᵢ| ≤ 1 + |y|`. -/
private theorem abs_coord_le (y : Vec n) (i : Fin n) : |y i| ≤ 1 + ‖y‖ := by
  have h : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  linarith [norm_nonneg y]

/-- `|ab| ≤ AB` when `|a| ≤ A` and `|b| ≤ B`. -/
private theorem abs_mul_le_mul_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)

/-- `|abc| ≤ ABC` when `|a| ≤ A`, `|b| ≤ B` and `|c| ≤ C`. -/
private theorem abs_mul_mul_le_of_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) : |a * b * c| ≤ A * B * C := by
  rw [abs_mul]
  exact mul_le_mul (abs_mul_le_mul_of_le ha hb) hc (abs_nonneg _)
    (mul_nonneg ((abs_nonneg a).trans ha) ((abs_nonneg b).trans hb))

/-- The second moments in vector form: `∫ yᵢ ⟪y, w⟫ M dy = wᵢ`. -/
private theorem integral_coord_mul_inner_mul_maxwellian (w : Vec n) (i : Fin n) :
    ∫ y : Vec n, y i * ⟪y, w⟫ * maxwellian y = w i := by
  have hij (j : Fin n) : Integrable fun y : Vec n => y i * y j * maxwellian y :=
    integrable_mul_maxwellian_of_abs_le_pow (by fun_prop) 1 2 fun y => by
      rw [abs_mul, one_mul, sq]
      exact mul_le_mul (abs_coord_le y i) (abs_coord_le y j) (abs_nonneg _) (by positivity)
  have e (y : Vec n) : y i * ⟪y, w⟫ * maxwellian y = ∑ j, w j * (y i * y j * maxwellian y) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun j _ => (hij j).const_mul _]
  simp only [integral_const_mul, integral_coord_mul_coord_mul_maxwellian, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The coordinates of a vector-valued velocity moment: `(∫ φ M y dy)ᵢ = ∫ yᵢ φ M dy` when every
`yⱼ φ M` is integrable. -/
theorem integral_mul_maxwellian_smul_apply {φ : Vec n → ℝ}
    (hφ : ∀ j, Integrable fun y => y j * φ y * maxwellian y) (i : Fin n) :
    (∫ y, (φ y * maxwellian y) • y) i = ∫ y, y i * φ y * maxwellian y := by
  have e (y : Vec n) : (φ y * maxwellian y) • y =
      ∑ j, (y j * φ y * maxwellian y) • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun j _ => (hφ j).smul_const _]
  simp only [integral_smul_const, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
    Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Derivatives of the fibers -/

/-- `∂_v F(x, ·)(y) = DF(x, y)(0, v)`. -/
private theorem fderiv_fiber_snd_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun y' => F (x, y')) y v = fderiv ℝ F (x, y) (0, v) := by
  have h : HasFDerivAt (fun y' => F (x, y'))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ (Vec n) (Vec n))) y :=
    hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  rw [h.fderiv]
  rfl

/-- `∂_v F(·, y)(x) = DF(x, y)(v, 0)`. -/
private theorem fderiv_fiber_fst_apply {F : Vec n × Vec n → ℝ} {x y : Vec n}
    (hF : DifferentiableAt ℝ F (x, y)) (v : Vec n) :
    fderiv ℝ (fun x' => F (x', y)) x v = fderiv ℝ F (x, y) (v, 0) := by
  have h : HasFDerivAt (fun x' => F (x', y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ (Vec n) (Vec n))) x :=
    hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  rw [h.fderiv]
  rfl

/-- `∂_u (A(·) c) = (∂_u A) c` for a differentiable family `A` of continuous linear maps. -/
private theorem fderiv_apply_const_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : E → G →L[ℝ] ℝ} {q : E}
    (hA : DifferentiableAt ℝ A q) (c : G) (u : E) :
    fderiv ℝ (fun q' => A q' c) q u = fderiv ℝ A q u c := by
  rw [fderiv_clm_apply hA (differentiableAt_const c)]
  simp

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

/-- `‖D(Df)‖ = ‖D²f‖`. -/
private theorem norm_fderiv_fderiv_eq {f : Vec n × Vec n → ℝ} (p : Vec n × Vec n) :
    ‖fderiv ℝ (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- `|Df(u, v)| ≤ ‖Df‖ (|u| + |v|)`. -/
private theorem abs_fderiv_apply_le (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n) (u v : Vec n) :
    |fderiv ℝ f p (u, v)| ≤ ‖fderiv ℝ f p‖ * (‖u‖ + ‖v‖) := by
  have h := (fderiv ℝ f p).le_opNorm (u, v)
  rw [Real.norm_eq_abs, Prod.norm_mk] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))

/-- `|D²f((0, eᵢ), (0, eᵢ))| ≤ ‖D²f‖`. -/
private theorem abs_fderiv_fderiv_apply_le (f : Vec n × Vec n → ℝ) (p : Vec n × Vec n)
    (i : Fin n) :
    |fderiv ℝ (fderiv ℝ f) p (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)| ≤
      ‖fderiv ℝ (fderiv ℝ f) p‖ := by
  have he : ‖((0 : Vec n), EuclideanSpace.single i (1 : ℝ))‖ = 1 := by simp
  have h := (fderiv ℝ (fderiv ℝ f) p).le_opNorm₂ (0, EuclideanSpace.single i 1)
    (0, EuclideanSpace.single i 1)
  rwa [he, mul_one, mul_one, Real.norm_eq_abs] at h

/-! ### The Ornstein–Uhlenbeck operator on the fibers -/

/-- `Lf = Σᵢ D²f((0, eᵢ), (0, eᵢ)) − Df(0, y)`. -/
private theorem ornsteinUhlenbeck_eq_sum {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (p : Vec n × Vec n) :
    ornsteinUhlenbeck f p = ∑ i, fderiv ℝ (fderiv ℝ f) p
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
      - fderiv ℝ f p (0, p.2) := by
  have hΔ : Δ (fun y' => f (p.1, y')) p.2 = ∑ i, fderiv ℝ (fderiv ℝ f) p
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply, fderiv_fderiv_fiber_snd hf]
    simp
  rw [ornsteinUhlenbeck, hΔ, real_inner_comm, inner_gradient_left,
    fderiv_fiber_snd_apply (hf.differentiable two_ne_zero _)]

/-- `|Lf| ≤ n ‖D²f‖ + |y| ‖Df‖`. -/
private theorem abs_ornsteinUhlenbeck_le {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 2 f)
    (p : Vec n × Vec n) :
    |ornsteinUhlenbeck f p| ≤ n * ‖fderiv ℝ (fderiv ℝ f) p‖ + ‖p.2‖ * ‖fderiv ℝ f p‖ := by
  rw [ornsteinUhlenbeck_eq_sum hf]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_fderiv_fderiv_apply_le f p i).trans ?_
    simp
  · have h := abs_fderiv_apply_le f p 0 p.2
    rw [norm_zero, zero_add] at h
    rw [mul_comm]
    exact h

/-- `Lf` is continuous on the phase space for smooth `f`. -/
private theorem continuous_ornsteinUhlenbeck {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (ornsteinUhlenbeck f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf).2
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := (contDiff_infty_iff_fderiv.1 hD).2
  rw [show ornsteinUhlenbeck f = fun p => ∑ i, fderiv ℝ (fderiv ℝ f) p
      (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)
    - fderiv ℝ f p (0, p.2) from funext (ornsteinUhlenbeck_eq_sum (hf.of_le (by simp)))]
  exact (continuous_finsetSum _ fun i _ =>
    (hDD.continuous.clm_apply continuous_const).clm_apply continuous_const).sub
    (hD.continuous.clm_apply (continuous_const.prodMk continuous_snd))

/-! ### The transport operator on the fibers -/

/-- `eq:T-decomposition` through the full derivative: `𝒯f = Df(b + y, −𝓑) + W f`. -/
private theorem transportOperator_eq_fderiv {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (p : Vec n × Vec n) :
    transportOperator b f p =
      fderiv ℝ f p (b p.1 + p.2, -transportCoeff b p) + transportWeight b p * f p := by
  obtain ⟨x, y⟩ := p
  have hd : DifferentiableAt ℝ f (x, y) := hf.differentiable one_ne_zero (x, y)
  rw [transportOperator_eq_decomposition hb hf (x, y)]
  dsimp only
  rw [real_inner_comm, inner_gradient_left, real_inner_comm _ (transportCoeff b (x, y)),
    inner_gradient_left, fderiv_fiber_fst_apply hd, fderiv_fiber_snd_apply hd]
  have e : ((b x + y, -transportCoeff b (x, y)) : Vec n × Vec n) =
      (b x + y, 0) - (0, transportCoeff b (x, y)) := by simp
  rw [e, map_sub]

/-- `|𝒯f(x, y)| ≤ C_x (1 + |y|)² (‖Df(x, y)‖ + |f(x, y)|)`. -/
private theorem abs_transportOperator_le {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (x y : Vec n) :
    |transportOperator b f (x, y)| ≤
      (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2 *
        (‖fderiv ℝ f (x, y)‖ + |f (x, y)|) := by
  rw [transportOperator_eq_fderiv hb hf (x, y)]
  dsimp only
  have hy := norm_nonneg y
  have hbx := norm_nonneg (b x)
  have hA := norm_nonneg (fderiv ℝ b x)
  have hD := norm_nonneg (fderiv ℝ f (x, y))
  have hv : ‖b x + y‖ ≤ (1 + ‖b x‖) * (1 + ‖y‖) :=
    (norm_add_le _ _).trans (by nlinarith)
  have hB : ‖transportCoeff b (x, y)‖ ≤ ‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖)) :=
    ((fderiv ℝ b x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hv hA)
  have hW : |transportWeight b (x, y)| ≤
      ‖y‖ * (‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖))) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hB hy)
  have hDv := abs_fderiv_apply_le f (x, y) (b x + y) (-transportCoeff b (x, y))
  rw [norm_neg] at hDv
  have hs : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
  have h1 : ‖b x + y‖ + ‖transportCoeff b (x, y)‖ ≤
      (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2 :=
    calc ‖b x + y‖ + ‖transportCoeff b (x, y)‖
        ≤ (1 + ‖b x‖) * (1 + ‖y‖) + ‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖)) :=
          add_le_add hv hB
      _ = (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) := by ring
      _ ≤ (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : ‖y‖ * (‖fderiv ℝ b x‖ * ((1 + ‖b x‖) * (1 + ‖y‖))) ≤
      (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2 := by
    nlinarith [mul_nonneg hA hbx, mul_nonneg (mul_nonneg hA hbx) hy, mul_nonneg hA hy]
  calc |fderiv ℝ f (x, y) (b x + y, -transportCoeff b (x, y))
        + transportWeight b (x, y) * f (x, y)|
      ≤ |fderiv ℝ f (x, y) (b x + y, -transportCoeff b (x, y))|
          + |transportWeight b (x, y)| * |f (x, y)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ ‖fderiv ℝ f (x, y)‖ * ((1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2)
          + ((1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2) * |f (x, y)| := by
        gcongr
        · exact hDv.trans (mul_le_mul_of_nonneg_left h1 hD)
        · exact hW.trans h2
    _ = (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2 *
          (‖fderiv ℝ f (x, y)‖ + |f (x, y)|) := by ring

/-- `y ↦ 𝒯f(x, y)` is continuous for `C¹` `b` and `f`. -/
private theorem continuous_transportOperator_fiber {b : Vec n → Vec n} (hb : ContDiff ℝ 1 b)
    {f : Vec n × Vec n → ℝ} (hf : ContDiff ℝ 1 f) (x : Vec n) :
    Continuous fun y => transportOperator b f (x, y) := by
  have hDc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hfc : Continuous f := hf.continuous
  simp only [transportOperator_eq_fderiv hb hf, transportWeight, transportCoeff]
  fun_prop

/-! ### Fiber integrability on `𝒮_M`

The polynomial velocity moment pairings that l.2135–2136 calls classical for `h, R ∈ 𝒮_M`: at
every position `x`, the fibers of `f`, `𝒯f` and `Lf` paired with `yᵢ` are integrable against `M`,
because the derivatives of `f ∈ 𝒮_M` are dominated uniformly in `x` by a function with finite
Gaussian moments of every order (`MemSM.exists_iteratedFDeriv_le`). -/

/-- `yᵢ f(x, ·) M` is integrable for `f ∈ 𝒮_M`. -/
theorem integrable_coord_mul_fiber {f : Vec n × Vec n → ℝ} (hf : MemSM f) (i : Fin n)
    (x : Vec n) : Integrable fun y => y i * f (x, y) * maxwellian y := by
  obtain ⟨G, hG, hfG⟩ := hf.exists_iteratedFDeriv_le 0
  refine integrable_mul_maxwellian_of_abs_le hG
    ((by fun_prop : Continuous fun y : Vec n => y i).mul
      (hf.1.continuous.comp (continuous_const.prodMk continuous_id))) 1 1 fun y => ?_
  have h0 : |f (x, y)| ≤ G y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hfG x y
  rw [abs_mul, one_mul, pow_one]
  exact mul_le_mul (abs_coord_le y i) h0 (abs_nonneg _) (by positivity)

/-- `yᵢ 𝒯f(x, ·) M` is integrable for `f ∈ 𝒮_M` and `C¹` `b`. -/
theorem integrable_coord_mul_transportOperator {b : Vec n → Vec n}
    (hb : ContDiff ℝ 1 b) {f : Vec n × Vec n → ℝ} (hf : MemSM f) (i : Fin n) (x : Vec n) :
    Integrable fun y => y i * transportOperator b f (x, y) * maxwellian y := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  obtain ⟨G₀, hG₀, hfG₀⟩ := hf.exists_iteratedFDeriv_le 0
  obtain ⟨G₁, hG₁, hfG₁⟩ := hf.exists_iteratedFDeriv_le 1
  refine integrable_mul_maxwellian_of_abs_le (G := fun y => G₁ y + G₀ y)
    (fun N => ((hG₁ N).add (hG₀ N)).congr (ae_of_all _ fun y => by
      simp only [Pi.add_apply]
      ring))
    ((by fun_prop : Continuous fun y : Vec n => y i).mul
      (continuous_transportOperator_fiber hb hf1 x))
    ((1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖)) 3 fun y => ?_
  have h0 : |f (x, y)| ≤ G₀ y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hfG₀ x y
  have h1 : ‖fderiv ℝ f (x, y)‖ ≤ G₁ y := by
    simpa only [norm_iteratedFDeriv_one] using hfG₁ x y
  have hT := (abs_transportOperator_le hb hf1 x y).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h0) (by positivity))
  rw [abs_mul]
  calc |y i| * |transportOperator b f (x, y)|
      ≤ (1 + ‖y‖) * ((1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * (1 + ‖y‖) ^ 2 * (G₁ y + G₀ y)) :=
        mul_le_mul (abs_coord_le y i) hT (abs_nonneg _) (by positivity)
    _ = (1 + ‖fderiv ℝ b x‖) * (1 + ‖b x‖) * ((1 + ‖y‖) ^ 3 * (G₁ y + G₀ y)) := by ring

/-- `yᵢ Lf(x, ·) M` is integrable for `f ∈ 𝒮_M`. -/
theorem integrable_coord_mul_ornsteinUhlenbeck {f : Vec n × Vec n → ℝ} (hf : MemSM f)
    (i : Fin n) (x : Vec n) :
    Integrable fun y => y i * ornsteinUhlenbeck f (x, y) * maxwellian y := by
  have hf2 : ContDiff ℝ 2 f := hf.1.of_le (by simp)
  obtain ⟨G₁, hG₁, hfG₁⟩ := hf.exists_iteratedFDeriv_le 1
  obtain ⟨G₂, hG₂, hfG₂⟩ := hf.exists_iteratedFDeriv_le 2
  refine integrable_mul_maxwellian_of_abs_le (G := fun y => G₂ y + G₁ y)
    (fun N => ((hG₂ N).add (hG₁ N)).congr (ae_of_all _ fun y => by
      simp only [Pi.add_apply]
      ring))
    ((by fun_prop : Continuous fun y : Vec n => y i).mul
      ((continuous_ornsteinUhlenbeck hf.1).comp (continuous_const.prodMk continuous_id)))
    (n + 1) 2 fun y => ?_
  have h1 : ‖fderiv ℝ f (x, y)‖ ≤ G₁ y := by
    simpa only [norm_iteratedFDeriv_one] using hfG₁ x y
  have h2 : ‖fderiv ℝ (fderiv ℝ f) (x, y)‖ ≤ G₂ y := by
    rw [norm_fderiv_fderiv_eq]
    exact hfG₂ x y
  have hG₁0 : 0 ≤ G₁ y := (norm_nonneg _).trans (hfG₁ x y)
  have hG₂0 : 0 ≤ G₂ y := (norm_nonneg _).trans (hfG₂ x y)
  have hy := norm_nonneg y
  have hL : |ornsteinUhlenbeck f (x, y)| ≤ n * G₂ y + ‖y‖ * G₁ y :=
    (abs_ornsteinUhlenbeck_le hf2 (x, y)).trans (add_le_add
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) (mul_le_mul_of_nonneg_left h1 hy))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL' : n * G₂ y + ‖y‖ * G₁ y ≤ (n + 1) * (1 + ‖y‖) * (G₂ y + G₁ y) := by
    nlinarith [mul_nonneg hn hG₂0, mul_nonneg hn hG₁0, mul_nonneg hy hG₂0, mul_nonneg hy hG₁0,
      mul_nonneg (mul_nonneg hn hy) hG₂0, mul_nonneg (mul_nonneg hn hy) hG₁0]
  rw [abs_mul]
  calc |y i| * |ornsteinUhlenbeck f (x, y)|
      ≤ (1 + ‖y‖) * ((n + 1) * (1 + ‖y‖) * (G₂ y + G₁ y)) :=
        mul_le_mul (abs_coord_le y i) (hL.trans hL') (abs_nonneg _) (by positivity)
    _ = (n + 1) * ((1 + ‖y‖) ^ 2 * (G₂ y + G₁ y)) := by ring

/-- The pairing of `L f` with `yᵢ` in `L²(M dy)`: by the symmetry of `L` (`ext:gaussian-ibp`)
and `L yᵢ = −yᵢ` (`eq:hermite-1`), `∫ yᵢ (Lf) M dy = −∫ yᵢ f M dy` (l.2853). -/
theorem integral_coord_mul_ornsteinUhlenbeck {f : Vec n × Vec n → ℝ} (hf : MemSM f)
    (i : Fin n) (x : Vec n) :
    ∫ y, y i * ornsteinUhlenbeck f (x, y) * maxwellian y =
      -∫ y, y i * f (x, y) * maxwellian y := by
  have hf2 : ContDiff ℝ 2 f := hf.1.of_le (by simp)
  have hd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf.1).2
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := (contDiff_infty_iff_fderiv.1 hD).2
  obtain ⟨G₀, hG₀, hfG₀⟩ := hf.exists_iteratedFDeriv_le 0
  obtain ⟨G₁, hG₁, hfG₁⟩ := hf.exists_iteratedFDeriv_le 1
  obtain ⟨G₂, hG₂, hfG₂⟩ := hf.exists_iteratedFDeriv_le 2
  have hF : ContDiff ℝ 2 fun y => f (x, y) := hf2.comp (contDiff_const.prodMk contDiff_id)
  set P : Vec n →L[ℝ] ℝ := EuclideanSpace.proj i with hP
  have hY : ContDiff ℝ 2 fun y : Vec n => y i := P.contDiff
  have hY1 : fderiv ℝ (fun y : Vec n => y i) = fun _ => P := funext fun y => P.hasFDerivAt.fderiv
  have hY2 (y : Vec n) : fderiv ℝ (fderiv ℝ fun y : Vec n => y i) y = 0 := by
    rw [hY1]
    exact fderiv_const_apply _
  have hPe (j : Fin n) : |P (EuclideanSpace.single j 1)| ≤ 1 := by
    rw [hP, PiLp.proj_apply, PiLp.single_apply]
    split_ifs <;> simp
  have e1 (y : Vec n) (j : Fin n) : fderiv ℝ (fun y' => f (x, y')) y (EuclideanSpace.single j 1) =
      fderiv ℝ f (x, y) (0, EuclideanSpace.single j 1) := fderiv_fiber_snd_apply (hd _) _
  have e2 (y : Vec n) (j : Fin n) : fderiv ℝ (fderiv ℝ fun y' => f (x, y')) y
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, EuclideanSpace.single j 1)
        (0, EuclideanSpace.single j 1) := fderiv_fderiv_fiber_snd hf2 x y _ _
  have b0 (y : Vec n) : |f (x, y)| ≤ G₀ y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hfG₀ x y
  have b1 (y : Vec n) (j : Fin n) : |fderiv ℝ f (x, y) (0, EuclideanSpace.single j 1)| ≤ G₁ y := by
    have h := abs_fderiv_apply_le f (x, y) 0 (EuclideanSpace.single j 1)
    rw [norm_zero, zero_add, PiLp.norm_single, norm_one, mul_one] at h
    exact h.trans (by simpa only [norm_iteratedFDeriv_one] using hfG₁ x y)
  have b2 (y : Vec n) (j : Fin n) : |fderiv ℝ (fderiv ℝ f) (x, y) (0, EuclideanSpace.single j 1)
      (0, EuclideanSpace.single j 1)| ≤ G₂ y :=
    (abs_fderiv_fderiv_apply_le f (x, y) j).trans (by rw [norm_fderiv_fderiv_eq]; exact hfG₂ x y)
  have c0 : Continuous fun y => f (x, y) := hf.1.continuous.comp
    (continuous_const.prodMk continuous_id)
  have c1 (j : Fin n) : Continuous fun y => fderiv ℝ f (x, y) (0, EuclideanSpace.single j 1) :=
    (hD.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have c2 (j : Fin n) : Continuous fun y => fderiv ℝ (fderiv ℝ f) (x, y)
      (0, EuclideanSpace.single j 1) (0, EuclideanSpace.single j 1) :=
    ((hDD.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const).clm_apply continuous_const
  have cy (j : Fin n) : Continuous fun y : Vec n => y j := by fun_prop
  have hsymm := integral_mul_ornsteinUhlenbeck_fiber_symm hF hY
    (fun j => by
      simp only [e2]
      refine integrable_mul_maxwellian_of_abs_le hG₂ ((c2 j).mul (cy i)) 1 1 fun y => ?_
      rw [abs_mul, one_mul, pow_one, mul_comm _ (G₂ y)]
      exact mul_le_mul (b2 y j) (abs_coord_le y i) (abs_nonneg _) ((abs_nonneg _).trans (b2 y j)))
    (fun j => by
      have e0 : (fun y => f (x, y) * fderiv ℝ (fderiv ℝ fun y : Vec n => y i) y
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) * maxwellian y) =
          fun _ => 0 := funext fun y => by simp [hY2]
      rw [e0]
      exact integrable_zero _ _ _)
    (fun j => by
      simp only [e1]
      refine integrable_mul_maxwellian_of_abs_le hG₁ (((cy j).mul (c1 j)).mul (cy i)) 1 2
        fun y => ?_
      calc |y j * fderiv ℝ f (x, y) (0, EuclideanSpace.single j 1) * y i|
          ≤ (1 + ‖y‖) * G₁ y * (1 + ‖y‖) :=
            abs_mul_mul_le_of_le (abs_coord_le y j) (b1 y j) (abs_coord_le y i)
        _ = 1 * ((1 + ‖y‖) ^ 2 * G₁ y) := by ring)
    (fun j => by
      simp only [hY1]
      refine integrable_mul_maxwellian_of_abs_le hG₀ (((cy j).mul c0).mul continuous_const) 1 1
        fun y => ?_
      calc |y j * f (x, y) * P (EuclideanSpace.single j 1)| ≤ (1 + ‖y‖) * G₀ y * 1 :=
            abs_mul_mul_le_of_le (abs_coord_le y j) (b0 y) (hPe j)
        _ = 1 * ((1 + ‖y‖) ^ 1 * G₀ y) := by ring)
    (fun j => by
      simp only [e1]
      refine integrable_mul_maxwellian_of_abs_le hG₁ ((c1 j).mul (cy i)) 1 1 fun y => ?_
      rw [abs_mul, one_mul, pow_one, mul_comm _ (G₁ y)]
      exact mul_le_mul (b1 y j) (abs_coord_le y i) (abs_nonneg _) ((abs_nonneg _).trans (b1 y j)))
    (fun j => by
      simp only [hY1]
      refine integrable_mul_maxwellian_of_abs_le hG₀ (c0.mul continuous_const) 1 0 fun y => ?_
      calc |f (x, y) * P (EuclideanSpace.single j 1)| ≤ G₀ y * 1 :=
            abs_mul_le_mul_of_le (b0 y) (hPe j)
        _ = 1 * ((1 + ‖y‖) ^ 0 * G₀ y) := by ring)
  have hLY (y : Vec n) : Δ (fun y : Vec n => y i) y - ⟪y, ∇ (fun y : Vec n => y i) y⟫ = -y i :=
    ornsteinUhlenbeck_coord i (x, y)
  calc ∫ y, y i * ornsteinUhlenbeck f (x, y) * maxwellian y
      = ∫ y, (Δ (fun y' => f (x, y')) y - ⟪y, ∇ (fun y' => f (x, y')) y⟫) * y i *
          maxwellian y := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [ornsteinUhlenbeck]
        ring
    _ = ∫ y, f (x, y) * (Δ (fun y : Vec n => y i) y - ⟪y, ∇ (fun y : Vec n => y i) y⟫) *
          maxwellian y := hsymm
    _ = -∫ y, y i * f (x, y) * maxwellian y := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [hLY]
        ring

/-! ### The moment identity -/

/-- **`∫ yᵢ r M dy = ∫ yᵢ h M dy`** (graph node
`lem:stationary-flux-defect-estimate#moment-identity`; `main-ndim-projection.tex` l.2842–2847):
`r = (I − Π) h = h − q`, where `q = Π h` does not depend on `y`, and `∫ yᵢ M dy = 0`
(`ext:gaussian-moments`, l.1360–1366). It holds for every `h`: if `yᵢ h M` is not integrable,
neither is `yᵢ r M`, and both sides vanish. -/
theorem maxwellianProjection_coord_mul_sub_maxwellianProjection (h : Vec n × Vec n → ℝ)
    (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun p => p.2 i * (h p - maxwellianProjection h p.1)) x =
      maxwellianProjection (fun p => p.2 i * h p) x := by
  show ∫ y, y i * (h (x, y) - maxwellianProjection h x) * maxwellian y =
    ∫ y, y i * h (x, y) * maxwellian y
  have hg : Integrable fun y : Vec n => y i * maxwellian y :=
    integrable_mul_maxwellian_of_abs_le_pow (by fun_prop) 1 1 fun y => by
      rw [one_mul, pow_one]
      exact abs_coord_le y i
  have e (y : Vec n) : y i * (h (x, y) - maxwellianProjection h x) * maxwellian y =
      y i * h (x, y) * maxwellian y - maxwellianProjection h x * (y i * maxwellian y) := by ring
  simp only [e]
  by_cases hF : Integrable fun y : Vec n => y i * h (x, y) * maxwellian y
  · rw [integral_sub hF (hg.const_mul _), integral_const_mul, integral_coord_mul_maxwellian,
      mul_zero, sub_zero]
  · have hF' : ¬Integrable fun y : Vec n =>
        y i * h (x, y) * maxwellian y - maxwellianProjection h x * (y i * maxwellian y) :=
      fun h' => hF ((h'.add (hg.const_mul (maxwellianProjection h x))).congr
        (ae_of_all _ fun y => by simp only [Pi.add_apply]; ring))
    rw [integral_undef hF, integral_undef hF']

/-- **The pairing of the error equation with `yᵢ`** (graph node
`lem:stationary-flux-defect-estimate#moment-identity`; `main-ndim-projection.tex` l.2848–2861):
if `h ∈ 𝒮_M` and `𝒯h − ε⁻¹ L h = −ε R`, then
`∫ yᵢ 𝒯h M dy + ε⁻¹ ∫ yᵢ h M dy = −ε ∫ yᵢ R M dy`, by the symmetry of `L` on `L²(M dy)`
(`ext:gaussian-ibp`, l.741–769) and `L yᵢ = −yᵢ` (`eq:hermite-1`, l.1332–1336). The pairings
converge since `h ∈ 𝒮_M` (l.2135–2136). It needs neither `ε > 0` nor any regularity of `R`;
for `ε = 0` the equation says `𝒯h = 0`. -/
theorem maxwellianProjection_coord_mul_transportOperator_add_inv_mul {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} {h R : Vec n × Vec n → ℝ} (hh : MemSM h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun p => p.2 i * transportOperator b h p) x
        + ε⁻¹ * maxwellianProjection (fun p => p.2 i * h p) x =
      -ε * maxwellianProjection (fun p => p.2 i * R p) x := by
  show (∫ y, y i * transportOperator b h (x, y) * maxwellian y)
      + ε⁻¹ * ∫ y, y i * h (x, y) * maxwellian y =
    -ε * ∫ y, y i * R (x, y) * maxwellian y
  have hT := integrable_coord_mul_transportOperator (hb.of_le (by simp)) hh i x
  have hL := integrable_coord_mul_ornsteinUhlenbeck hh i x
  have e (y : Vec n) : -ε * (y i * R (x, y) * maxwellian y) =
      y i * transportOperator b h (x, y) * maxwellian y
        - ε⁻¹ * (y i * ornsteinUhlenbeck h (x, y) * maxwellian y) := by
    calc -ε * (y i * R (x, y) * maxwellian y) = y i * (-ε * R (x, y)) * maxwellian y := by ring
      _ = y i * (transportOperator b h (x, y) - ε⁻¹ * ornsteinUhlenbeck h (x, y)) *
          maxwellian y := by rw [heq (x, y)]
      _ = _ := by ring
  rw [← integral_const_mul (-ε), integral_congr_ae (ae_of_all _ e),
    integral_sub hT (hL.const_mul _), integral_const_mul ε⁻¹,
    integral_coord_mul_ornsteinUhlenbeck hh i x]
  ring

/-- **`Π𝓑 = c`** (graph node `lem:stationary-flux-defect-estimate#moment-identity`;
`main-ndim-projection.tex` l.2875): the Gaussian average of the transport coefficient
`𝓑 = (D_x b)(b + y)` of `eq:B-W-def` (l.1120–1124) is the acceleration `c = (D_x b) b` (l.639),
since `∫ M dy = 1` and `∫ y M dy = 0` (`ext:gaussian-moments`, l.1360–1366). It holds for
every `b`. -/
theorem maxwellianProjection_transportCoeff (b : Vec n → Vec n) (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun p => transportCoeff b p i) x = acceleration b x i := by
  show ∫ y, transportCoeff b (x, y) i * maxwellian y = acceleration b x i
  have e (y : Vec n) : transportCoeff b (x, y) i * maxwellian y =
      acceleration b x i * maxwellian y + fderiv ℝ b x y i * maxwellian y := by
    simp only [transportCoeff, acceleration, map_add, PiLp.add_apply, add_mul]
  have hM : Integrable fun y : Vec n => acceleration b x i * maxwellian y :=
    integrable_mul_maxwellian_of_abs_le_pow continuous_const |acceleration b x i| 0 fun y => by
      simp
  have hA : Integrable fun y : Vec n => fderiv ℝ b x y i * maxwellian y :=
    integrable_mul_maxwellian_of_abs_le_pow (by fun_prop) ‖fderiv ℝ b x‖ 1 fun y => by
      rw [pow_one]
      calc |fderiv ℝ b x y i| ≤ ‖fderiv ℝ b x y‖ := by
            simpa using PiLp.norm_apply_le (fderiv ℝ b x y) i
        _ ≤ ‖fderiv ℝ b x‖ * ‖y‖ := (fderiv ℝ b x).le_opNorm y
        _ ≤ ‖fderiv ℝ b x‖ * (1 + ‖y‖) := by
            gcongr
            linarith
  have hodd : ∫ y : Vec n, fderiv ℝ b x y i * maxwellian y = 0 :=
    integral_mul_maxwellian_of_odd fun y => by simp only [map_neg, PiLp.neg_apply]
  rw [integral_congr_ae (ae_of_all _ e), integral_add hM hA, integral_const_mul,
    integral_maxwellian, mul_one, hodd, add_zero]

/-- **`Π(yᵢ 𝒯a) = ∂ᵢa + cᵢ a`** (graph node `lem:stationary-flux-defect-estimate#moment-identity`;
`main-ndim-projection.tex` l.2873–2878, where it is applied to `a = q`): for a `C¹` spatial
density `a = a(x)`, regarded as a function of `(x, y)` independent of `y`,
`Π(y 𝒯a) = ∇ₓa + c a`. By `eq:T-decomposition` (l.1130–1137),
`𝒯a = (b + y)·∇ₓa + W a` with `W = y·c + y·(D_x b) y`; the Gaussian moments
`∫ yᵢ M dy = 0`, `∫ yᵢ yⱼ M dy = δᵢⱼ` and `∫ yᵢ yⱼ yₖ M dy = 0` (`ext:gaussian-moments`,
l.1360–1366) give the identity. It needs neither `∇ₓ·b = 0` nor periodicity. -/
theorem maxwellianProjection_coord_mul_transportOperator_fun_fst {b : Vec n → Vec n}
    (hb : ContDiff ℝ 1 b) {a : Vec n → ℝ} (ha : ContDiff ℝ 1 a) (i : Fin n) (x : Vec n) :
    maxwellianProjection (fun p => p.2 i * transportOperator b (fun p' => a p'.1) p) x =
      (∇ a x + a x • acceleration b x) i := by
  show ∫ y, y i * transportOperator b (fun p' => a p'.1) (x, y) * maxwellian y = _
  have ha' : ContDiff ℝ 1 fun q : Vec n × Vec n => a q.1 := ha.comp contDiff_fst
  have hT (y : Vec n) : y i * transportOperator b (fun p' => a p'.1) (x, y) * maxwellian y =
      y i * ⟪y, ∇ a x + a x • acceleration b x⟫ * maxwellian y +
        y i * (⟪b x, ∇ a x⟫ + a x * ⟪y, fderiv ℝ b x y⟫) * maxwellian y := by
    rw [transportOperator_eq_decomposition hb ha' (x, y)]
    dsimp only
    rw [gradient_fun_const, inner_zero_right, sub_zero]
    simp only [transportWeight, transportCoeff, acceleration, map_add, inner_add_left,
      inner_add_right, real_inner_smul_right]
    ring
  have hE : Integrable fun y : Vec n => y i * ⟪y, ∇ a x + a x • acceleration b x⟫ * maxwellian y :=
    integrable_mul_maxwellian_of_abs_le_pow (by fun_prop) ‖∇ a x + a x • acceleration b x‖ 2
      fun y => by
        rw [abs_mul]
        calc |y i| * |⟪y, ∇ a x + a x • acceleration b x⟫|
            ≤ (1 + ‖y‖) * ((1 + ‖y‖) * ‖∇ a x + a x • acceleration b x‖) := by
              gcongr
              · exact abs_coord_le y i
              · exact (abs_real_inner_le_norm _ _).trans (by gcongr; linarith)
          _ = ‖∇ a x + a x • acceleration b x‖ * (1 + ‖y‖) ^ 2 := by ring
  have hO : Integrable fun y : Vec n =>
      y i * (⟪b x, ∇ a x⟫ + a x * ⟪y, fderiv ℝ b x y⟫) * maxwellian y := by
    have h₁ : Integrable fun y : Vec n => y i * maxwellian y :=
      integrable_mul_maxwellian_of_abs_le_pow (by fun_prop) 1 1 fun y => by
        rw [one_mul, pow_one]
        exact abs_coord_le y i
    have h₂ : Integrable fun y : Vec n => y i * ⟪y, fderiv ℝ b x y⟫ * maxwellian y :=
      integrable_mul_maxwellian_of_abs_le_pow (by fun_prop) ‖fderiv ℝ b x‖ 3 fun y => by
        have hy := norm_nonneg y
        rw [abs_mul]
        calc |y i| * |⟪y, fderiv ℝ b x y⟫| ≤ (1 + ‖y‖) * ((1 + ‖y‖) * (‖fderiv ℝ b x‖ *
              (1 + ‖y‖))) := by
              gcongr
              · exact abs_coord_le y i
              · refine (abs_real_inner_le_norm _ _).trans ?_
                gcongr
                · linarith
                · exact ((fderiv ℝ b x).le_opNorm y).trans (by gcongr; linarith)
          _ = ‖fderiv ℝ b x‖ * (1 + ‖y‖) ^ 3 := by ring
    refine ((h₁.const_mul ⟪b x, ∇ a x⟫).add (h₂.const_mul (a x))).congr
      (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]
    ring
  have hodd : ∫ y : Vec n, y i * (⟪b x, ∇ a x⟫ + a x * ⟪y, fderiv ℝ b x y⟫) * maxwellian y = 0 :=
    integral_mul_maxwellian_of_odd fun y => by
      simp only [PiLp.neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      ring
  rw [integral_congr_ae (ae_of_all _ hT), integral_add hE hO,
    integral_coord_mul_inner_mul_maxwellian, hodd, add_zero]

/-- **The flux-defect moment identity `eq:flux-defect-moment-identity`** (graph node
`lem:stationary-flux-defect-estimate#moment-identity`; `main-ndim-projection.tex` l.2879–2887):
if `h ∈ 𝒮_M`, `ε > 0` and `𝒯h − ε⁻¹ L h = −ε R`, then the flux defect
`𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)` of `eq:flux-defect` (l.2117–2125), with `q = Π h` and
`r = (I − Π) h`, is `𝒟_ε = −ε ∫ y 𝒯r M dy − ε² ∫ y R M dy`. The proof is the source's: the two
identities above, `Π(y 𝒯q) = ∇ₓq + c q`, and `𝒯h = 𝒯q + 𝒯r` for `h = q + r` (l.2879); the
pairings converge since `h`, `q` and `r` are in `𝒮_M` (l.2135–2136). The source `R` needs no
regularity: for `ε ≠ 0` the equation determines it. -/
theorem fluxDefect_eq_neg_moment {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) {ε : ℝ}
    (hε : 0 < ε) {h R : Vec n × Vec n → ℝ} (hh : MemSM h)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (x : Vec n) :
    fluxDefect b ε h x =
      -ε • (∫ y, (transportOperator b (fun p => h p - maxwellianProjection h p.1) (x, y)
            * maxwellian y) • y)
        - ε ^ 2 • ∫ y, (R (x, y) * maxwellian y) • y := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hε0 : ε ≠ 0 := hε.ne'
  have hq := hh.maxwellianProjection_fst
  have hr := hh.sub_maxwellianProjection_fst
  -- `𝒯` is additive on `h = q + r`.
  have hadd (p : Vec n × Vec n) : transportOperator b h p =
      transportOperator b (fun p => maxwellianProjection h p.1) p +
        transportOperator b (fun p => h p - maxwellianProjection h p.1) p := by
    rw [transportOperator_eq_fderiv hb1 (hh.1.of_le (by simp)) p,
      transportOperator_eq_fderiv hb1 (hq.1.of_le (by simp)) p,
      transportOperator_eq_fderiv hb1 (hr.1.of_le (by simp)) p,
      fderiv_fun_sub (hh.1.differentiable (by simp) p) (hq.1.differentiable (by simp) p),
      sub_apply]
    ring
  -- For `ε ≠ 0` the equation determines `R`.
  have hR (p : Vec n × Vec n) :
      R p = -ε⁻¹ * (transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p) := by
    rw [heq p]
    field_simp
  have iT (j : Fin n) := integrable_coord_mul_transportOperator hb1 hh j x
  have iL (j : Fin n) := integrable_coord_mul_ornsteinUhlenbeck hh j x
  have iR (j : Fin n) : Integrable fun y => y j * R (x, y) * maxwellian y :=
    (((iT j).const_mul (-ε⁻¹)).add ((iL j).const_mul (ε⁻¹ * ε⁻¹))).congr
      (ae_of_all _ fun y => by
        simp only [Pi.add_apply, hR (x, y)]
        ring)
  have ir (j : Fin n) :
      Integrable fun y => y j * (h (x, y) - maxwellianProjection h x) * maxwellian y :=
    integrable_coord_mul_fiber hr j x
  have iTr (j : Fin n) : Integrable fun y =>
      y j * transportOperator b (fun p => h p - maxwellianProjection h p.1) (x, y) *
        maxwellian y :=
    integrable_coord_mul_transportOperator hb1 hr j x
  have iTq (j : Fin n) : Integrable fun y =>
      y j * transportOperator b (fun p => maxwellianProjection h p.1) (x, y) * maxwellian y :=
    integrable_coord_mul_transportOperator hb1 hq j x
  ext i
  have h1 : ∫ y, y i * (h (x, y) - maxwellianProjection h x) * maxwellian y =
      ∫ y, y i * h (x, y) * maxwellian y :=
    maxwellianProjection_coord_mul_sub_maxwellianProjection h i x
  have h2 : (∫ y, y i * transportOperator b h (x, y) * maxwellian y)
        + ε⁻¹ * ∫ y, y i * h (x, y) * maxwellian y =
      -ε * ∫ y, y i * R (x, y) * maxwellian y :=
    maxwellianProjection_coord_mul_transportOperator_add_inv_mul hb hh heq i x
  have h4 : ∫ y, y i * transportOperator b (fun p => maxwellianProjection h p.1) (x, y) *
        maxwellian y =
      (∇ (maxwellianProjection h) x + maxwellianProjection h x • acceleration b x) i :=
    maxwellianProjection_coord_mul_transportOperator_fun_fst hb1
      (hh.contDiff_maxwellianProjection.of_le (by simp)) i x
  have hsplit : ∫ y, y i * transportOperator b h (x, y) * maxwellian y =
      (∫ y, y i * transportOperator b (fun p => maxwellianProjection h p.1) (x, y) *
          maxwellian y) +
        ∫ y, y i * transportOperator b (fun p => h p - maxwellianProjection h p.1) (x, y) *
          maxwellian y := by
    rw [← integral_add (iTq i) (iTr i)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [hadd (x, y)]
    ring
  have c1 : (∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y) i =
      ∫ y, y i * (h (x, y) - maxwellianProjection h x) * maxwellian y :=
    integral_mul_maxwellian_smul_apply ir i
  have c2 : (∫ y, (transportOperator b (fun p => h p - maxwellianProjection h p.1) (x, y) *
        maxwellian y) • y) i =
      ∫ y, y i * transportOperator b (fun p => h p - maxwellianProjection h p.1) (x, y) *
        maxwellian y :=
    integral_mul_maxwellian_smul_apply iTr i
  have c3 : (∫ y, (R (x, y) * maxwellian y) • y) i = ∫ y, y i * R (x, y) * maxwellian y :=
    integral_mul_maxwellian_smul_apply iR i
  have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0
  simp only [fluxDefect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h4 ⊢
  rw [c1, c2, c3]
  linear_combination h1 + ε * h2 - ε * hsplit - ε * h4 -
    (∫ y, y i * h (x, y) * maxwellian y) * hinv

end StationaryKFP
