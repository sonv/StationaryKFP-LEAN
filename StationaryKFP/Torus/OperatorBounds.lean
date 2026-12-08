/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `H⁻¹` bounds for the weak transport and diffusion operators

Graph node `eq:rate-operator-bounds` of `main-ndim-projection.tex` (commit `1f1676f`),
l.673–680: for `w ∈ H¹(𝕋ⁿ)`,
`‖b·∇ₓw‖_{H⁻¹} ≤ ‖b‖_{L^∞} ‖w‖_{L²}` and `‖Gw‖_{H⁻¹} ≤ C_G ‖w‖_{H¹}` with `C_G = 1 + ‖c‖_{L^∞}`.
The weak operators are those of `eq:weak-operators` (l.663–672), the norms are those of
l.648–658, and both are defined in `StationaryKFP.Torus.Sobolev`.

The proof is the Cauchy–Schwarz step of the source, carried out in `ℝ≥0∞`. Let `(φ, Dφ)` be an
`H¹` pair with `‖φ‖_{H¹} ≤ 1`. The modulus of a pairing is at most the `L¹` norm of its integrand,
Hölder's inequality bounds that norm, and `‖∇ₓφ‖_{L²} ≤ ‖φ‖_{H¹} ≤ 1`. For `G`, Minkowski's
inequality gives `‖∇ₓw + c w‖_{L²} ≤ ‖∇ₓw‖_{L²} + ‖c‖_{L^∞} ‖w‖_{L²} ≤ (1 + ‖c‖_{L^∞}) ‖w‖_{H¹}`.

The pairing bounds hold for every `b`, `w` and `Dw`, because `eLpNorm` is `∞` on functions that
are not almost everywhere strongly measurable. So the proofs use neither the standing assumptions
on `b` (`asm:standing-b`), which in the source make `‖b‖_{L^∞}` and `‖c‖_{L^∞}` finite, nor the
hypotheses on `w`.
-/

public section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- `‖w‖_{L²} ≤ ‖w‖_{H¹}`. -/
private theorem torusL2Norm_le_h1Norm (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm w ≤ h1Norm w Dw := by
  rw [h1Norm, one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_self_add

/-- `‖∇ₓw‖_{L²} ≤ ‖w‖_{H¹}`. -/
private theorem torusL2Norm_grad_le_h1Norm (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm Dw ≤ h1Norm w Dw := by
  rw [h1Norm, one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_add_self

/-- The pairing bound behind `‖b·∇ₓw‖_{H⁻¹} ≤ ‖b‖_{L^∞} ‖w‖_{L²}`: if `‖φ‖_{H¹} ≤ 1`, then
`|∫ w b·Dφ dx| ≤ ‖b‖_{L^∞} ‖w‖_{L²}`. It holds for every `b` and `w`. -/
private theorem enorm_weakTransport_le (b : Vec n → Vec n) (w φ : Vec n → ℝ)
    (Dφ : Vec n → Vec n) (hφ : h1Norm φ Dφ ≤ 1) :
    ‖weakTransport b w φ Dφ‖ₑ ≤ eLpNorm b ⊤ torusVolume * torusL2Norm w := by
  have hDφ : eLpNorm Dφ 2 torusVolume ≤ 1 := (torusL2Norm_grad_le_h1Norm φ Dφ).trans hφ
  -- Hölder with exponents `(∞, 2; 2)`: `‖b·Dφ‖_{L²} ≤ ‖b‖_{L^∞} ‖Dφ‖_{L²}`.
  have hbDφ : eLpNorm (fun x => ⟪b x, Dφ x⟫) 2 torusVolume ≤
      eLpNorm b ⊤ torusVolume * eLpNorm Dφ 2 torusVolume := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos (μ := torusVolume) (f := b) (g := Dφ) 2
        (fun u v : Vec n => ⟪u, v⟫) 1 continuous_inner
        (.of_forall fun x => by rw [one_mul]; exact nnnorm_inner_le_nnnorm _ _) two_pos
  -- Hölder with exponents `(2, 2; 1)`: `‖w b·Dφ‖_{L¹} ≤ ‖w‖_{L²} ‖b·Dφ‖_{L²}`.
  have hwbDφ : eLpNorm (fun x => w x * ⟪b x, Dφ x⟫) 1 torusVolume ≤
      eLpNorm w 2 torusVolume * eLpNorm (fun x => ⟪b x, Dφ x⟫) 2 torusVolume := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm_of_pos (μ := torusVolume) (p := 2) (q := 2)
        (f := w) (g := fun x => ⟪b x, Dφ x⟫) (fun s t : ℝ => s * t) 1 continuous_mul
        (.of_forall fun x => by rw [one_mul]; exact nnnorm_mul_le _ _) one_pos
  rw [torusL2Norm]
  calc ‖weakTransport b w φ Dφ‖ₑ = ‖∫ x, w x * ⟪b x, Dφ x⟫ ∂torusVolume‖ₑ := by
        rw [weakTransport, enorm_neg]
    _ ≤ ∫⁻ x, ‖w x * ⟪b x, Dφ x⟫‖ₑ ∂torusVolume := enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm (fun x => w x * ⟪b x, Dφ x⟫) 1 torusVolume := lintegral_enorm_le_eLpNorm_one
    _ ≤ eLpNorm w 2 torusVolume * (eLpNorm b ⊤ torusVolume * 1) := by
        refine hwbDφ.trans ?_
        gcongr
        exact hbDφ.trans (by gcongr)
    _ = eLpNorm b ⊤ torusVolume * eLpNorm w 2 torusVolume := by rw [mul_one, mul_comm]

/-- The pairing bound behind `‖Gw‖_{H⁻¹} ≤ (1 + ‖c‖_{L^∞}) ‖w‖_{H¹}`: if `‖φ‖_{H¹} ≤ 1`, then
`|∫ (Dw + c w)·Dφ dx| ≤ (1 + ‖c‖_{L^∞}) ‖w‖_{H¹}`. It holds for every `b`, `w` and `Dw`. -/
private theorem enorm_weakDiffusion_le (b : Vec n → Vec n) (w : Vec n → ℝ) (Dw : Vec n → Vec n)
    (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) (hφ : h1Norm φ Dφ ≤ 1) :
    ‖weakDiffusion b w Dw φ Dφ‖ₑ ≤
      (1 + eLpNorm (acceleration b) ⊤ torusVolume) * h1Norm w Dw := by
  have hDφ : eLpNorm Dφ 2 torusVolume ≤ 1 := (torusL2Norm_grad_le_h1Norm φ Dφ).trans hφ
  -- Hölder with exponents `(2, 2; 1)`: `‖(Dw + w c)·Dφ‖_{L¹} ≤ ‖Dw + w c‖_{L²} ‖Dφ‖_{L²}`.
  have hpair : eLpNorm (fun x => ⟪Dw x + w x • acceleration b x, Dφ x⟫) 1 torusVolume ≤
      eLpNorm (fun x => Dw x + w x • acceleration b x) 2 torusVolume *
        eLpNorm Dφ 2 torusVolume := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm_of_pos (μ := torusVolume) (p := 2) (q := 2)
        (f := fun x => Dw x + w x • acceleration b x) (g := Dφ) (fun u v : Vec n => ⟪u, v⟫) 1
        continuous_inner (.of_forall fun x => by rw [one_mul]; exact nnnorm_inner_le_nnnorm _ _)
        one_pos
  -- Minkowski, then Hölder with exponents `(2, ∞; 2)`: `‖w c‖_{L²} ≤ ‖w‖_{L²} ‖c‖_{L^∞}`.
  have hsum : eLpNorm (fun x => Dw x + w x • acceleration b x) 2 torusVolume ≤
      eLpNorm Dw 2 torusVolume +
        eLpNorm w 2 torusVolume * eLpNorm (acceleration b) ⊤ torusVolume :=
    (eLpNorm_add_le (f := Dw) (g := w • acceleration b) one_le_two).trans <| by
      gcongr
      exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos 2 two_pos
  calc ‖weakDiffusion b w Dw φ Dφ‖ₑ
      = ‖∫ x, ⟪Dw x + w x • acceleration b x, Dφ x⟫ ∂torusVolume‖ₑ := by
        rw [weakDiffusion, enorm_neg]
    _ ≤ ∫⁻ x, ‖⟪Dw x + w x • acceleration b x, Dφ x⟫‖ₑ ∂torusVolume :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm (fun x => ⟪Dw x + w x • acceleration b x, Dφ x⟫) 1 torusVolume :=
        lintegral_enorm_le_eLpNorm_one
    _ ≤ (h1Norm w Dw + h1Norm w Dw * eLpNorm (acceleration b) ⊤ torusVolume) * 1 := by
        refine hpair.trans ?_
        gcongr
        refine hsum.trans ?_
        gcongr
        · exact torusL2Norm_grad_le_h1Norm w Dw
        · exact torusL2Norm_le_h1Norm w Dw
    _ = (1 + eLpNorm (acceleration b) ⊤ torusVolume) * h1Norm w Dw := by ring

/-- **`‖b·∇ₓw‖_{H⁻¹} ≤ ‖b‖_{L^∞} ‖w‖_{L²}`**, the first bound of graph node
`eq:rate-operator-bounds` (`main-ndim-projection.tex`, l.673–680), for the weak transport
operator `⟨b·∇ₓw, φ⟩ = −∫ w b·∇ₓφ dx` of `eq:weak-operators` (l.663–672) and the norms of
l.648–658. -/
theorem hMinusOneNorm_weakTransport_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {w : Vec n → ℝ} (hw : MemLp w 2 torusVolume) :
    hMinusOneNorm (weakTransport b w) ≤ eLpNorm b ⊤ torusVolume * torusL2Norm w := by
  -- The bound holds for every `b` and `w` (`enorm_weakTransport_le`), so `hb`, `hb_per` and `hw`
  -- are not needed; the next line only references them for the unused-variables linter.
  have _ := hb; have _ := hb_per; have _ := hw
  rw [hMinusOneNorm]
  exact iSup_le fun φ => iSup_le fun Dφ => iSup_le fun _ => iSup_le fun hφ =>
    enorm_weakTransport_le b w φ Dφ hφ

/-- **`‖Gw‖_{H⁻¹} ≤ C_G ‖w‖_{H¹}` with `C_G = 1 + ‖c‖_{L^∞}`**, the second bound of graph node
`eq:rate-operator-bounds` (`main-ndim-projection.tex`, l.673–680), for the weak diffusion
operator `⟨Gw, φ⟩ = −∫ (∇ₓw + c w)·∇ₓφ dx` of `eq:weak-operators` (l.663–672), where
`c = (D_x b) b`, and the norms of l.648–658. -/
theorem hMinusOneNorm_weakDiffusion_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {w : Vec n → ℝ} {Dw : Vec n → Vec n}
    (hw : IsPeriodicH1With w Dw) :
    hMinusOneNorm (weakDiffusion b w Dw) ≤
      (1 + eLpNorm (acceleration b) ⊤ torusVolume) * h1Norm w Dw := by
  -- The bound holds for every `b`, `w` and `Dw` (`enorm_weakDiffusion_le`), so `hb`, `hb_per`
  -- and `hw` are not needed; the next line only references them for the unused-variables linter.
  have _ := hb; have _ := hb_per; have _ := hw
  rw [hMinusOneNorm]
  exact iSup_le fun φ => iSup_le fun Dφ => iSup_le fun _ => iSup_le fun hφ =>
    enorm_weakDiffusion_le b w Dw φ Dφ hφ

end StationaryKFP
