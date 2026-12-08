/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import StationaryKFP.Macroscopic.CorrectedFlux
public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1

/-!
# Norms, duality and regularity on the torus

Infrastructure, no graph node. These lemmas serve the smooth resolvent estimate of `lem:resolvent`
(i) (`Macroscopic/ResolventEstimate`) and its use at `lem:basic-stationary-macro-micro#macro-bounds`
(`Kinetic/MacroBounds`), the splitting `eq:intro-splitting` (`Approximation/WeightedSplitting`) and
other modules. The source is `main-ndim-projection.tex` at commit `1f1676f`.

* **Norms as real integrals.** A square integrable real function has
  `‖f‖_{L²(μ)} = (∫ f² dμ)^{1/2}` for every measure `μ`
  (`eLpNorm_two_eq_ofReal_sqrt_integral_sq`), and for `w, Dw ∈ L²(𝕋ⁿ)` the `H¹` norm of
  l.648–652 is `‖w‖_{H¹} = (∫ w² + ∫ |Dw|²)^{1/2}` (`h1Norm_eq_ofReal_sqrt_integral`).
* **Homogeneity.** `‖c φ‖_{H¹} = |c| ‖φ‖_{H¹}` (`h1Norm_const_mul`), and the weak transport and
  diffusion pairings of `eq:weak-operators` (l.663–671) are homogeneous in the test pair
  (`weakTransport_const_mul`, `weakDiffusion_const_mul`).
* **`H⁻¹–H¹` duality.** A homogeneous functional `ℓ` on the `H¹` pairs with
  `‖ℓ‖_{H⁻¹} ≤ S` (the dual norm of l.653–658, `hMinusOneNorm`) and `S ≥ 0` satisfies
  `|⟨ℓ, θ⟩| ≤ S ‖θ‖_{H¹}` for every `θ ∈ H¹(𝕋ⁿ)`, the duality bound of l.2050
  (`abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le`). If `‖θ‖_{H¹} = 0`, every multiple of `θ` is
  admissible in the supremum, so the pairing vanishes; otherwise `θ/‖θ‖_{H¹}` is admissible.
* **Cauchy–Schwarz** for continuous vector fields on the cell
  (`integral_norm_mul_norm_le_sqrt_mul_sqrt`).
* **Regularity.** The divergence of a `C¹` field is continuous and the divergence of a periodic
  field is periodic (`continuous_divergence`, `isPeriodic_divergence`; the bound on `∇ₓ·c` in
  `A_b`, l.2070), and the corrected flux `F w − ε ∇ₓw` (`J_ε` for `w = u_ε`, l.2030) of a smooth,
  respectively periodic, density in a smooth, respectively periodic, flow is smooth, respectively
  periodic (`contDiff_correctedFlux`, `isPeriodic_correctedFlux`).

Seven of these lemmas are public copies of private helpers that were already proved:
`eLpNorm_two_eq_ofReal_sqrt_integral_sq` (`Approximation/CorrectorTwoSidedBound`),
`h1Norm_eq_ofReal_sqrt_integral` (`Approximation/CorrectorCoercivity`),
`integral_norm_mul_norm_le_sqrt_mul_sqrt` (`Macroscopic/LogGradientBound`),
`continuous_divergence` and `isPeriodic_divergence` (`Macroscopic/KatoBound` and other modules),
`contDiff_correctedFlux` (`Macroscopic/WeightedDirichlet`, `Kinetic/MacroEquation`) and
`isPeriodic_correctedFlux` (`Macroscopic/WeightedDirichlet`).
Those modules keep their private copies.
The homogeneity and duality lemmas are new.


No lemma here concerns the solution `u_ε` or the kinetic density `ρ_∞^ε`. The module imports no
`Kinetic` module, so that macroscopic modules such as `Macroscopic/ResolventEstimate` can import it.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The `L²` and `H¹` norms as real integrals -/

/-- **The `L²` norm as a real integral**, for any measure (infrastructure, no graph node): a square
integrable real function has `‖f‖_{L²(μ)} = (∫ f² dμ)^{1/2}`. Public copy of the private helper of
`Approximation/CorrectorTwoSidedBound`; `Approximation/WeightedSplitting` uses it for `𝓗`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow,
    ENNReal.toReal_ofNat, one_div]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **The `H¹` norm as a real integral** (infrastructure, no graph node): for `w, Dw ∈ L²(𝕋ⁿ)`,
`‖w‖_{H¹} = (∫ w² + ∫ |Dw|²)^{1/2}`, the norm of l.648–652. Public copy of the private helper of
`Approximation/CorrectorCoercivity`; `Macroscopic/ResolventEstimate` uses it for form (B). -/
theorem h1Norm_eq_ofReal_sqrt_integral {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : MemLp w 2 torusVolume) (hDw : MemLp Dw 2 torusVolume) :
    h1Norm w Dw = ENNReal.ofReal
      (Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume)) := by
  have hX : 0 ≤ ∫ x, w x ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  have hY : 0 ≤ ∫ x, ‖Dw x‖ ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  -- The `L²` norm of the vector field `Dw` as a real integral.
  have hD : eLpNorm Dw 2 torusVolume =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖Dw x‖ ^ 2 ∂torusVolume)) := by
    rw [hDw.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    norm_num
  change (eLpNorm w 2 torusVolume ^ 2 + eLpNorm Dw 2 torusVolume ^ 2) ^ (1 / 2 : ℝ) = _
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hw, hD, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hX, Real.sq_sqrt hY,
    ← ENNReal.ofReal_add hX hY, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hX hY) (by norm_num),
    ← Real.sqrt_eq_rpow]

/-! ### Homogeneity -/

/-- **Homogeneity of the `H¹` norm** (infrastructure, no graph node): `‖c φ‖_{H¹} = |c| ‖φ‖_{H¹}`
for every pair `(φ, Dφ)` and every real `c`. -/
theorem h1Norm_const_mul (c : ℝ) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) :
    h1Norm (fun x => c * φ x) (fun x => c • Dφ x) = ‖c‖ₑ * h1Norm φ Dφ := by
  have h1 : eLpNorm (fun x => c * φ x) 2 torusVolume = ‖c‖ₑ * eLpNorm φ 2 torusVolume :=
    eLpNorm_const_smul c φ 2 torusVolume
  have h2 : eLpNorm (fun x => c • Dφ x) 2 torusVolume = ‖c‖ₑ * eLpNorm Dφ 2 torusVolume :=
    eLpNorm_const_smul c Dφ 2 torusVolume
  change (eLpNorm (fun x => c * φ x) 2 torusVolume ^ 2
      + eLpNorm (fun x => c • Dφ x) 2 torusVolume ^ 2) ^ (1 / 2 : ℝ) =
    ‖c‖ₑ * (eLpNorm φ 2 torusVolume ^ 2 + eLpNorm Dφ 2 torusVolume ^ 2) ^ (1 / 2 : ℝ)
  rw [h1, h2, mul_pow, mul_pow, ← mul_add,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Homogeneity of the weak transport operator** (infrastructure, no graph node):
`⟨b·∇ₓw, c φ⟩ = c ⟨b·∇ₓw, φ⟩` for the pairing of `eq:weak-operators` (l.664–671), for every `b`,
`w`, `c` and pair `(φ, Dφ)`. -/
theorem weakTransport_const_mul (b : Vec n → Vec n) (w : Vec n → ℝ) (c : ℝ) (φ : Vec n → ℝ)
    (Dφ : Vec n → Vec n) :
    weakTransport b w (fun x => c * φ x) (fun x => c • Dφ x) = c * weakTransport b w φ Dφ := by
  change -∫ x, w x * ⟪b x, c • Dφ x⟫ ∂torusVolume = c * -∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume
  have h : ∀ x, w x * ⟪b x, c • Dφ x⟫ = c * (w x * ⟪b x, Dφ x⟫) := fun x => by
    rw [real_inner_smul_right]
    ring
  simp only [h, integral_const_mul, mul_neg]

/-- **Homogeneity of the weak diffusion operator** (infrastructure, no graph node):
`⟨G w, c φ⟩ = c ⟨G w, φ⟩` for the pairing of `eq:weak-operators` (l.664–671), for every `b`,
`(w, Dw)`, `c` and pair `(φ, Dφ)`. -/
theorem weakDiffusion_const_mul (b : Vec n → Vec n) (w : Vec n → ℝ) (Dw : Vec n → Vec n)
    (c : ℝ) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) :
    weakDiffusion b w Dw (fun x => c * φ x) (fun x => c • Dφ x) =
      c * weakDiffusion b w Dw φ Dφ := by
  change -∫ x, ⟪Dw x + w x • acceleration b x, c • Dφ x⟫ ∂torusVolume =
    c * -∫ x, ⟪Dw x + w x • acceleration b x, Dφ x⟫ ∂torusVolume
  simp only [real_inner_smul_right, integral_const_mul, mul_neg]

/-! ### `H⁻¹–H¹` duality -/

/-- **`H⁻¹–H¹` duality** (infrastructure, no graph node; the duality bound of l.2050): a
functional `ℓ` on `H¹` pairs that is homogeneous and has `‖ℓ‖_{H⁻¹} ≤ S` with `S ≥ 0` satisfies
`|⟨ℓ, θ⟩| ≤ S ‖θ‖_{H¹}` for every `θ ∈ H¹(𝕋ⁿ)`. The real bound `S` avoids `∞ · 0 = 0`. -/
theorem abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le
    {ℓ : (Vec n → ℝ) → (Vec n → Vec n) → ℝ}
    (hℓ : ∀ (c : ℝ) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n),
      ℓ (fun x => c * φ x) (fun x => c • Dφ x) = c * ℓ φ Dφ)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : hMinusOneNorm ℓ ≤ ENNReal.ofReal S)
    {θ : Vec n → ℝ} {Dθ : Vec n → Vec n} (hθ : IsPeriodicH1With θ Dθ) :
    |ℓ θ Dθ| ≤ S * (h1Norm θ Dθ).toReal := by
  -- The dual norm bounds the pairing with every multiple of `θ` of `H¹` norm at most one.
  have key : ∀ c : ℝ, ‖c‖ₑ * h1Norm θ Dθ ≤ 1 → |c| * |ℓ θ Dθ| ≤ S := fun c hc => by
    have hpair : IsPeriodicH1With (fun x => c * θ x) (fun x => c • Dθ x) := hθ.const_mul c
    have hnorm : h1Norm (fun x => c * θ x) (fun x => c • Dθ x) ≤ 1 := by
      rwa [h1Norm_const_mul]
    have hle : ‖ℓ (fun x => c * θ x) (fun x => c • Dθ x)‖ₑ ≤ hMinusOneNorm ℓ := by
      change _ ≤ ⨆ (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) (_ : IsPeriodicH1With φ Dφ)
        (_ : h1Norm φ Dφ ≤ 1), ‖ℓ φ Dφ‖ₑ
      exact le_iSup_of_le (fun x => c * θ x) (le_iSup_of_le (fun x => c • Dθ x)
        (le_iSup_of_le hpair (le_iSup_of_le hnorm le_rfl)))
    have h := hle.trans hS
    rw [hℓ, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hS0, abs_mul] at h
    exact h
  -- The `H¹` norm of an `H¹` pair is finite.
  have hfin : h1Norm θ Dθ ≠ ⊤ := by
    have h1 : eLpNorm θ 2 torusVolume ≠ ⊤ := hθ.2.2.1.eLpNorm_ne_top
    have h2 : eLpNorm Dθ 2 torusVolume ≠ ⊤ := hθ.2.2.2.1.eLpNorm_ne_top
    change (eLpNorm θ 2 torusVolume ^ 2 + eLpNorm Dθ 2 torusVolume ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top h1, ENNReal.pow_ne_top h2⟩)
  set t := (h1Norm θ Dθ).toReal with ht
  have hteq : h1Norm θ Dθ = ENNReal.ofReal t := (ENNReal.ofReal_toReal hfin).symm
  rcases (ENNReal.toReal_nonneg (a := h1Norm θ Dθ)).eq_or_lt with h0 | hpos
  · -- `‖θ‖_{H¹} = 0`: every multiple of `θ` is admissible, so the pairing vanishes.
    rw [← ht] at h0
    rw [← h0, mul_zero]
    by_contra hneg
    rw [not_le] at hneg
    have hc := key ((S + 1) / |ℓ θ Dθ|) (by rw [hteq, ← h0]; simp)
    rw [abs_of_pos (div_pos (by linarith) hneg), div_mul_cancel₀ _ hneg.ne'] at hc
    linarith
  · -- `‖θ‖_{H¹} = t > 0`: the multiple `θ/t` is admissible.
    rw [← ht] at hpos
    have hc := key t⁻¹ (by
      rw [hteq, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hpos),
        ← ENNReal.ofReal_mul (inv_pos.2 hpos).le, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one])
    rw [abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos] at hc
    linarith [mul_comm S t]

/-! ### Cauchy–Schwarz on the cell -/

/-- **Cauchy–Schwarz on the cell for vector fields** (infrastructure, no graph node): for continuous
`f, g`, `∫_{𝕋ⁿ} |f| |g| ≤ (∫_{𝕋ⁿ} |f|²)^{1/2} (∫_{𝕋ⁿ} |g|²)^{1/2}`. Public copy of the helper of
`Macroscopic/LogGradientBound`; `Macroscopic/ResolventEstimate` uses it for the divergence form. -/
theorem integral_norm_mul_norm_le_sqrt_mul_sqrt {f g : Vec n → Vec n}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂torusVolume ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂torusVolume) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂torusVolume) := by
  have hf2 : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) torusVolume := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_torus_of_continuous hf.norm
  have hg2 : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) torusVolume := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_torus_of_continuous hg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (g x)) hf2 hg2
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact h

/-! ### Continuity and periodicity of a divergence -/

/-- **The divergence of a `C¹` field is continuous** (infrastructure, no graph node). Public copy
of the private helpers of `Macroscopic/WeightedDirichlet`, `Macroscopic/KatoBound` and six other
modules; `Macroscopic/ResolventEstimate` uses it for the bound on `∇ₓ·c` in `A_b` (l.2070). -/
theorem continuous_divergence {F : Vec n → Vec n} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  show Continuous fun x => ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- **The divergence of a periodic field is periodic** (infrastructure, no graph node). Public
copy of the private helpers of `Macroscopic/KatoBound`, `Approximation/CorrectorPointwise` and
four other modules. -/
theorem isPeriodic_divergence {F : Vec n → Vec n} (hF : IsPeriodic F) :
    IsPeriodic (divergence F) := fun z x => by
  show ∑ i, fderiv ℝ F (x + latticeVec z) (EuclideanSpace.single i 1) i =
    ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
  rw [isPeriodic_fderiv hF z x]

/-! ### Smoothness and periodicity of the corrected flux -/

/-- **The corrected flux of a smooth density is smooth** (infrastructure, no graph node): the
flux `F w − ε ∇ₓw` (`J_ε` for `w = u_ε`, l.2030). Public copy of the private helpers of
`Macroscopic/WeightedDirichlet` and `Kinetic/MacroEquation`. -/
theorem contDiff_correctedFlux {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    {w : Vec n → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (correctedFlux b ε w) := by
  show ContDiff ℝ ∞ fun x => w x • correctedDrift b ε x - ε • ∇ w x
  exact (hw.smul (contDiff_correctedDrift hb ε)).sub ((contDiff_gradient hw).const_smul ε)

/-- **The corrected flux of a periodic density is periodic** (infrastructure, no graph node).
Public copy of the private helper of `Macroscopic/WeightedDirichlet`. -/
theorem isPeriodic_correctedFlux {b : Vec n → Vec n} (hb_per : IsPeriodic b) (ε : ℝ)
    {w : Vec n → ℝ} (hw : IsPeriodic w) : IsPeriodic (correctedFlux b ε w) := fun z x => by
  show w (x + latticeVec z) • (b (x + latticeVec z) - ε • acceleration b (x + latticeVec z))
      - ε • ∇ w (x + latticeVec z) = w x • (b x - ε • acceleration b x) - ε • ∇ w x
  rw [hw z x, hb_per z x, hb_per.isPeriodic_acceleration z x, isPeriodic_gradient hw z x]

end StationaryKFP
