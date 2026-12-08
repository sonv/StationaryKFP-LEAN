/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Torus.OperatorBounds
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.Bounded
import StationaryKFP.Calculus.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The dual norm, the weak pairings and smooth multipliers on `H¹(𝕋ⁿ)`

Infrastructure, no graph node (source commit `1f1676f`): the algebra of the dual norm
`hMinusOneNorm` of l.653–658, the linearity of the weak pairings of `eq:weak-operators`
(l.663–671) in the density slot, the continuity bound of the resolvent pairing built from
`eq:rate-operator-bounds` (l.673–680), and `H¹(𝕋ⁿ)` times a smooth periodic multiplier.
They carry the smooth forms to `H¹` along the approximants of the density lemma (ruling R6;
the source's "by approximation", l.2068–2069). Nothing uses a mollifier library or outside
code.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Private helpers -/

/-- Hölder's inequality `‖⟪F, G⟫‖_{L¹} ≤ ‖F‖_{L²} ‖G‖_{L²}` on the cell, for every two fields. -/
private theorem eLpNorm_one_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : Vec n → E) :
    eLpNorm (fun x => ⟪F x, G x⟫) 1 torusVolume ≤
      eLpNorm F 2 torusVolume * eLpNorm G 2 torusVolume := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm_of_pos (μ := torusVolume) (p := 2) (q := 2)
      (f := F) (g := G) (fun u v : E => ⟪u, v⟫) 1 continuous_inner
      (.of_forall fun x => by rw [one_mul]; exact nnnorm_inner_le_nnnorm _ _) one_pos

/-- A scalar `L²` function times an essentially bounded field is a field in `L²`. -/
private theorem memLp_smul_field {f : Vec n → ℝ} (hf : MemLp f 2 torusVolume)
    {V : Vec n → Vec n} (hV : MemLp V ⊤ torusVolume) :
    MemLp (fun x => f x • V x) 2 torusVolume :=
  lt_of_le_of_lt (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos (φ := f) (f := V) 2 two_pos)
    (ENNReal.mul_lt_top hf hV)

/-- The inner product of two `L²` fields is integrable on the cell. -/
private theorem integrable_inner_two {F G : Vec n → Vec n}
    (hF : MemLp F 2 torusVolume) (hG : MemLp G 2 torusVolume) :
    Integrable (fun x => ⟪F x, G x⟫) torusVolume :=
  memLp_one_iff_integrable.1
    (lt_of_le_of_lt (eLpNorm_one_inner_le _ _) (ENNReal.mul_lt_top hF hG))

/-- `‖w‖_{L²} ≤ ‖w‖_{H¹}` (a private copy of the private helper of `Torus/OperatorBounds`). -/
private theorem l2_le_h1Norm (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm w ≤ h1Norm w Dw := by
  show torusL2Norm w ≤ (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_self_add

/-- `‖∇ₓw‖_{L²} ≤ ‖w‖_{H¹}` (a private copy of the private helper of `Torus/OperatorBounds`). -/
private theorem grad_l2_le_h1Norm (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm Dw ≤ h1Norm w Dw := by
  show torusL2Norm Dw ≤ (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_add_self

/-- Every admissible pairing is bounded by the dual norm. -/
private theorem enorm_le_hMinusOneNorm (ℓ : (Vec n → ℝ) → (Vec n → Vec n) → ℝ)
    {φ : Vec n → ℝ} {Dφ : Vec n → Vec n} (hφ : IsPeriodicH1With φ Dφ) (h1 : h1Norm φ Dφ ≤ 1) :
    ‖ℓ φ Dφ‖ₑ ≤ hMinusOneNorm ℓ :=
  le_iSup_of_le φ (le_iSup_of_le Dφ (le_iSup_of_le hφ (le_iSup_of_le h1 le_rfl)))

/-- The product rule for gradients of `C¹` functions. -/
private theorem gradient_mul_eq {v w : Vec n → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (x : Vec n) : ∇ (fun y => v y * w y) x = v x • ∇ w x + w x • ∇ v x := by
  have hvd : DifferentiableAt ℝ v x := (hv.differentiable one_ne_zero) x
  have hwd : DifferentiableAt ℝ w x := (hw.differentiable one_ne_zero) x
  ext i
  rw [show (fun y => v y * w y) = v * w from rfl, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, gradient_apply, gradient_apply, gradient_apply, fderiv_mul hvd hwd]
  simp

/-! ### The dual norm -/

/-- **Subadditivity of the dual norm** (infrastructure, no graph node): `‖ℓ + ℓ'‖_{H⁻¹} ≤
‖ℓ‖_{H⁻¹} + ‖ℓ'‖_{H⁻¹}` for the dual norm of l.653–658 (`hMinusOneNorm`), for every two
functionals: `‖a + b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ` under the supremum. -/
theorem hMinusOneNorm_add_le (ℓ ℓ' : (Vec n → ℝ) → (Vec n → Vec n) → ℝ) :
    hMinusOneNorm (fun φ Dφ => ℓ φ Dφ + ℓ' φ Dφ) ≤ hMinusOneNorm ℓ + hMinusOneNorm ℓ' :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun hφ => iSup_le fun h1 =>
    (enorm_add_le _ _).trans (add_le_add (enorm_le_hMinusOneNorm ℓ hφ h1)
      (enorm_le_hMinusOneNorm ℓ' hφ h1))

/-- **Homogeneity of the dual norm** (infrastructure, no graph node): `‖c ℓ‖_{H⁻¹} =
|c| ‖ℓ‖_{H⁻¹}`, by `ENNReal.mul_iSup` under each supremum. -/
theorem hMinusOneNorm_const_mul (c : ℝ) (ℓ : (Vec n → ℝ) → (Vec n → Vec n) → ℝ) :
    hMinusOneNorm (fun φ Dφ => c * ℓ φ Dφ) = ‖c‖ₑ * hMinusOneNorm ℓ := by
  show (⨆ (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) (_ : IsPeriodicH1With φ Dφ)
      (_ : h1Norm φ Dφ ≤ 1), ‖c * ℓ φ Dφ‖ₑ) =
    ‖c‖ₑ * ⨆ (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) (_ : IsPeriodicH1With φ Dφ)
      (_ : h1Norm φ Dφ ≤ 1), ‖ℓ φ Dφ‖ₑ
  simp only [ENNReal.mul_iSup, enorm_mul]

/-- **The dual norm sees only `H¹` pairs** (infrastructure, no graph node): two functionals that
agree on every `H¹` pair have the same dual norm. -/
theorem hMinusOneNorm_congr {ℓ ℓ' : (Vec n → ℝ) → (Vec n → Vec n) → ℝ}
    (h : ∀ φ Dφ, IsPeriodicH1With φ Dφ → ℓ φ Dφ = ℓ' φ Dφ) :
    hMinusOneNorm ℓ = hMinusOneNorm ℓ' :=
  iSup_congr fun φ => iSup_congr fun Dφ => iSup_congr fun hφ => iSup_congr fun _ => by
    rw [h φ Dφ hφ]

/-! ### Linearity of the weak pairings in the density -/

/-- **Linearity of the weak transport pairing in the density** (infrastructure, no graph node):
`⟨b·∇ₓ(w − v), φ⟩ = ⟨b·∇ₓw, φ⟩ − ⟨b·∇ₓv, φ⟩` for the pairing of `eq:weak-operators`
(l.663–671), when `b` is essentially bounded and `w, v, Dφ ∈ L²`, so that both integrands are
integrable (Hölder); the Bochner integral of a non-integrable function is `0`, so these
hypotheses are needed. -/
theorem weakTransport_sub_left {b : Vec n → Vec n} (hb : MemLp b ⊤ torusVolume)
    {w v : Vec n → ℝ} (hw : MemLp w 2 torusVolume) (hv : MemLp v 2 torusVolume)
    (φ : Vec n → ℝ) {Dφ : Vec n → Vec n} (hDφ : MemLp Dφ 2 torusVolume) :
    weakTransport b (fun x => w x - v x) φ Dφ =
      weakTransport b w φ Dφ - weakTransport b v φ Dφ := by
  have hint : ∀ {g : Vec n → ℝ}, MemLp g 2 torusVolume →
      Integrable (fun x => g x * ⟪b x, Dφ x⟫) torusVolume := fun hg =>
    (integrable_inner_two (memLp_smul_field hg hb) hDφ).congr
      (ae_of_all _ fun x => real_inner_smul_left _ _ _)
  show -∫ x, (w x - v x) * ⟪b x, Dφ x⟫ ∂torusVolume =
    -∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume - -∫ x, v x * ⟪b x, Dφ x⟫ ∂torusVolume
  simp only [sub_mul]
  rw [integral_sub (hint hw) (hint hv)]
  ring

/-- **Homogeneity of the weak transport pairing in the density** (infrastructure, no graph node):
`⟨b·∇ₓ(c w), φ⟩ = c ⟨b·∇ₓw, φ⟩`, for every `b`, `w`, `c` and pair `(φ, Dφ)`
(`integral_const_mul`). It is the density-slot companion of `weakTransport_const_mul`. -/
theorem weakTransport_const_mul_left (b : Vec n → Vec n) (c : ℝ) (w φ : Vec n → ℝ)
    (Dφ : Vec n → Vec n) :
    weakTransport b (fun x => c * w x) φ Dφ = c * weakTransport b w φ Dφ := by
  show -∫ x, c * w x * ⟪b x, Dφ x⟫ ∂torusVolume = c * -∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume
  simp only [mul_assoc]
  rw [integral_const_mul]
  ring

/-- **Linearity of the weak diffusion pairing in the density** (infrastructure, no graph node):
`⟨G(w − v), φ⟩ = ⟨G w, φ⟩ − ⟨G v, φ⟩` for the pairing of `eq:weak-operators` (l.663–671), with
gradients `Dw − Dv`, when the acceleration `c` is essentially bounded and `w, Dw, v, Dv, Dφ ∈ L²`
(Hölder; needed for the same reason as in `weakTransport_sub_left`). -/
theorem weakDiffusion_sub_left {b : Vec n → Vec n}
    (hc : MemLp (acceleration b) ⊤ torusVolume) {w v : Vec n → ℝ} {Dw Dv : Vec n → Vec n}
    (hw : MemLp w 2 torusVolume) (hDw : MemLp Dw 2 torusVolume) (hv : MemLp v 2 torusVolume)
    (hDv : MemLp Dv 2 torusVolume) (φ : Vec n → ℝ) {Dφ : Vec n → Vec n}
    (hDφ : MemLp Dφ 2 torusVolume) :
    weakDiffusion b (fun x => w x - v x) (fun x => Dw x - Dv x) φ Dφ =
      weakDiffusion b w Dw φ Dφ - weakDiffusion b v Dv φ Dφ := by
  have hint : ∀ {g : Vec n → ℝ} {Dg : Vec n → Vec n}, MemLp g 2 torusVolume →
      MemLp Dg 2 torusVolume →
      Integrable (fun x => ⟪Dg x + g x • acceleration b x, Dφ x⟫) torusVolume := fun hg hDg =>
    integrable_inner_two (hDg.add (memLp_smul_field hg hc)) hDφ
  show -∫ x, ⟪(Dw x - Dv x) + (w x - v x) • acceleration b x, Dφ x⟫ ∂torusVolume =
    -∫ x, ⟪Dw x + w x • acceleration b x, Dφ x⟫ ∂torusVolume -
      -∫ x, ⟪Dv x + v x • acceleration b x, Dφ x⟫ ∂torusVolume
  have e : ∀ x, ⟪(Dw x - Dv x) + (w x - v x) • acceleration b x, Dφ x⟫ =
      ⟪Dw x + w x • acceleration b x, Dφ x⟫ - ⟪Dv x + v x • acceleration b x, Dφ x⟫ := by
    intro x
    rw [← inner_sub_left, sub_smul]
    congr 1
    abel
  simp only [e]
  rw [integral_sub (hint hw hDw) (hint hv hDv)]
  ring

/-- **Homogeneity of the weak diffusion pairing in the density** (infrastructure, no graph node):
`⟨G(c w), φ⟩ = c ⟨G w, φ⟩`, with gradient `c Dw`, for every `b`, `(w, Dw)`, `c` and `(φ, Dφ)`. -/
theorem weakDiffusion_const_mul_left (b : Vec n → Vec n) (c : ℝ) (w : Vec n → ℝ)
    (Dw : Vec n → Vec n) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) :
    weakDiffusion b (fun x => c * w x) (fun x => c • Dw x) φ Dφ =
      c * weakDiffusion b w Dw φ Dφ := by
  show -∫ x, ⟪c • Dw x + (c * w x) • acceleration b x, Dφ x⟫ ∂torusVolume =
    c * -∫ x, ⟪Dw x + w x • acceleration b x, Dφ x⟫ ∂torusVolume
  have e : ∀ x, ⟪c • Dw x + (c * w x) • acceleration b x, Dφ x⟫ =
      c * ⟪Dw x + w x • acceleration b x, Dφ x⟫ := by
    intro x
    rw [← real_inner_smul_left, smul_add, smul_smul]
  simp only [e]
  rw [integral_const_mul]
  ring

/-! ### The continuity bound of the resolvent pairing -/

/-- **The continuity bound of the resolvent pairing** (infrastructure, no graph node): for
`w ∈ H¹(𝕋ⁿ)` and every real `ε`, `‖𝓛_ε w‖_{H⁻¹} ≤ ‖b‖_{L^∞} ‖w‖_{L²} + |ε| C_G ‖w‖_{H¹}` with
`C_G = 1 + ‖c‖_{L^∞}`, for the weak pairing `⟨𝓛_ε w, φ⟩ = ⟨b·∇ₓw, φ⟩ − ε ⟨G w, φ⟩`
(`eq:Leps-def`, l.686–692, and `eq:weak-operators`). Route: subadditivity and homogeneity of the
dual norm and the bounds `hMinusOneNorm_weakTransport_le` and `hMinusOneNorm_weakDiffusion_le`
(`eq:rate-operator-bounds`, l.673–680, `Torus/OperatorBounds`). With the approximants of the density
lemma and the linearity lemmas it gives `‖𝓛_ε v_N − 𝓛_ε w‖_{H⁻¹} → 0`. The hypotheses on `b` and `w`
are those of `eq:rate-operator-bounds` and of these bounds; they are kept for that reason, not for
truth (the bound holds for every `b` and `w`, as the comments of `Torus/OperatorBounds` say), and
every consumer has them. -/
theorem hMinusOneNorm_weakTransport_sub_mul_weakDiffusion_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {w : Vec n → ℝ}
    {Dw : Vec n → Vec n} (hw : IsPeriodicH1With w Dw) :
    hMinusOneNorm (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ) ≤
      eLpNorm b ⊤ torusVolume * torusL2Norm w +
        ‖ε‖ₑ * ((1 + eLpNorm (acceleration b) ⊤ torusVolume) * h1Norm w Dw) := by
  have e : (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w Dw φ Dφ) =
      fun φ Dφ => weakTransport b w φ Dφ + -ε * weakDiffusion b w Dw φ Dφ := by
    funext φ Dφ
    ring
  rw [e]
  refine (hMinusOneNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hMinusOneNorm_weakTransport_le hb hb_per hw.2.2.1
  · rw [hMinusOneNorm_const_mul (-ε) (weakDiffusion b w Dw), enorm_neg]
    exact mul_le_mul_right (hMinusOneNorm_weakDiffusion_le hb hb_per hw) _

/-! ### Smooth multipliers -/

/-- **`H¹(𝕋ⁿ)` times a smooth periodic multiplier** (infrastructure, no graph node): for
`w ∈ H¹(𝕋ⁿ)` and a smooth `ℤⁿ`-periodic `ψ`, `ψ w ∈ H¹(𝕋ⁿ)` with weak gradient
`ψ Dw + w ∇ψ`. Route: periodicity and `L²` from the boundedness of `ψ` and `∇ψ`
(`IsPeriodic.memLp_top`); for a test function `φ ∈ C_c^∞(ℝⁿ)`,
`ψ ∇φ = ∇(ψ φ) − φ ∇ψ`, and `ψ φ` is again a test function, so the weak gradient of `w` gives
`∫ ψ w ∇φ = −∫ φ (ψ Dw + w ∇ψ)` (the integrands are integrable: `w` and `Dw` are locally
integrable, `IsPeriodicH1With.locallyIntegrable`). -/
theorem IsPeriodicH1With.contDiff_mul {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_per : IsPeriodic ψ) :
    IsPeriodicH1With (fun x => ψ x * w x) (fun x => ψ x • Dw x + w x • ∇ ψ x) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hgψ : Continuous (∇ ψ) := continuous_gradient hψ1
  have hgψ_per : IsPeriodic (∇ ψ) := isPeriodic_gradient hψ_per
  have hψ_top : MemLp ψ ⊤ torusVolume := hψ_per.memLp_top hψ.continuous
  have hgψ_top : MemLp (∇ ψ) ⊤ torusVolume := hgψ_per.memLp_top hgψ
  refine ⟨fun z x => by simp only [hψ_per z x, hw.1 z x],
    fun z x => by simp only [hψ_per z x, hw.1 z x, hw.2.1 z x, hgψ_per z x],
    lt_of_le_of_lt (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := ψ) (f := w) 2 two_pos)
      (ENNReal.mul_lt_top hψ_top hw.2.2.1),
    (show MemLp (fun x => ψ x • Dw x) 2 torusVolume from
      lt_of_le_of_lt (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := ψ) (f := Dw) 2
        two_pos) (ENNReal.mul_lt_top hψ_top hw.2.2.2.1)).add
        (memLp_smul_field hw.2.2.1 hgψ_top), fun φ hφ hφc => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hgφ : Continuous (∇ φ) := continuous_gradient hφ1
  have hgφc : HasCompactSupport (∇ φ) :=
    (hφc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Vec n)).symm) (map_zero _)
  have hl := hw.locallyIntegrable
  have hDl := hw.locallyIntegrable_grad
  have Ia : Integrable fun x => w x • (ψ x • ∇ φ x) :=
    hl.integrable_smul_right_of_hasCompactSupport (hψ.continuous.smul hgφ)
      (hgφc.smul_left (f := ψ))
  have Ib : Integrable fun x => w x • (φ x • ∇ ψ x) :=
    hl.integrable_smul_right_of_hasCompactSupport (hφ.continuous.smul hgψ)
      (hφc.smul_right (f' := ∇ ψ))
  have Ic : Integrable fun x => (ψ x * φ x) • Dw x :=
    hDl.integrable_smul_left_of_hasCompactSupport (hψ.continuous.mul hφ.continuous)
      (hφc.mul_left (f := ψ))
  have key := hw.2.2.2.2 (fun x => ψ x * φ x) (hψ.mul hφ) (hφc.mul_left (f := ψ))
  rw [show ∇ (fun x => ψ x * φ x) = fun x => ψ x • ∇ φ x + φ x • ∇ ψ x from
    funext (gradient_mul_eq hψ1 hφ1)] at key
  simp only [smul_add] at key
  rw [integral_add Ia Ib] at key
  have hC : ∫ x, (ψ x * φ x) • Dw x =
      -((∫ x, w x • (ψ x • ∇ φ x)) + ∫ x, w x • (φ x • ∇ ψ x)) := by
    rw [key, neg_neg]
  have e1 : (fun x => (ψ x * w x) • ∇ φ x) = fun x => w x • (ψ x • ∇ φ x) := by
    funext x
    rw [smul_smul, mul_comm]
  have e2 : (fun x => φ x • (ψ x • Dw x + w x • ∇ ψ x)) =
      fun x => (ψ x * φ x) • Dw x + w x • (φ x • ∇ ψ x) := by
    funext x
    rw [smul_add, smul_smul, mul_comm, smul_comm]
  rw [e1, e2, integral_add Ic Ib, hC]
  abel

/-- **The `H¹` bound for a multiplier** (infrastructure, no graph node): for every `ψ` and every
pair `(w, Dw)`, `‖(ψ w, ψ Dw + w ∇ψ)‖_{H¹} ≤ 2 (‖ψ‖_{L^∞} + ‖∇ψ‖_{L^∞}) ‖(w, Dw)‖_{H¹}`. Applied to
a difference `(v − w, Dv − Dw)` it is the continuity of the previous target in `H¹` (used by
`Macroscopic/ResolventEstimateH1` with `ψ = 1/u_ε`). Route, with no hypothesis on `ψ`, `w` or `Dw`:
`eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos`, `eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos`,
Minkowski, and `(x² + y²)^{1/2} ≤ x + y ≤ 2 ‖(w, Dw)‖_{H¹}`. -/
theorem h1Norm_mul_le {ψ : Vec n → ℝ} (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    h1Norm (fun x => ψ x * w x) (fun x => ψ x • Dw x + w x • ∇ ψ x) ≤
      2 * (eLpNorm ψ ⊤ torusVolume + eLpNorm (∇ ψ) ⊤ torusVolume) * h1Norm w Dw := by
  set A := eLpNorm ψ ⊤ torusVolume
  set B := eLpNorm (∇ ψ) ⊤ torusVolume
  have hX : torusL2Norm (fun x => ψ x * w x) ≤ A * torusL2Norm w :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := ψ) (f := w) 2 two_pos
  have hY : torusL2Norm (fun x => ψ x • Dw x + w x • ∇ ψ x) ≤
      A * torusL2Norm Dw + torusL2Norm w * B :=
    (eLpNorm_add_le (f := fun x => ψ x • Dw x) (g := fun x => w x • ∇ ψ x) one_le_two).trans
      (add_le_add (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := ψ) (f := Dw) 2 two_pos)
        (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos (φ := w) (f := ∇ ψ) 2 two_pos))
  have hsq : ∀ X Y : ℝ≥0∞, (X ^ 2 + Y ^ 2) ^ (1 / 2 : ℝ) ≤ X + Y := by
    intro X Y
    rw [one_div, ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two]
    calc X ^ 2 + Y ^ 2 ≤ X ^ 2 + Y ^ 2 + 2 * X * Y := le_self_add
      _ = (X + Y) ^ 2 := by ring
  have ha := l2_le_h1Norm w Dw
  have hb := grad_l2_le_h1Norm w Dw
  calc h1Norm (fun x => ψ x * w x) (fun x => ψ x • Dw x + w x • ∇ ψ x)
      ≤ torusL2Norm (fun x => ψ x * w x) + torusL2Norm (fun x => ψ x • Dw x + w x • ∇ ψ x) :=
        hsq _ _
    _ ≤ A * torusL2Norm w + (A * torusL2Norm Dw + torusL2Norm w * B) := add_le_add hX hY
    _ ≤ A * h1Norm w Dw + (A * h1Norm w Dw + h1Norm w Dw * B) := by gcongr
    _ = (2 * A + B) * h1Norm w Dw := by ring
    _ ≤ (2 * A + 2 * B) * h1Norm w Dw := by
        gcongr
        exact le_mul_of_one_le_left zero_le one_le_two
    _ = 2 * (A + B) * h1Norm w Dw := by ring

end StationaryKFP
