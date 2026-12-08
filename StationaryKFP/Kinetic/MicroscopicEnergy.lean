/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
import StationaryKFP.Approximation.Projection
import StationaryKFP.Kinetic.DifferentiatedEnergy
import StationaryKFP.Kinetic.OrnsteinUhlenbeckEnergy
import StationaryKFP.Kinetic.SymmetricTransport

/-!
# The microscopic energy identity

Step 4 ("Microscopic energy identity") of the proof of `lem:basic-stationary-macro-micro` in
`main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:basic-stationary-macro-micro#micro-energy`, l.2382–2408). Let `h, R ∈ 𝒮_M` satisfy the
first equation `𝒯h − ε⁻¹ Lh = −εR` of `eq:stationary-pair-hypotheses` and `Π R = 0`
(l.2097–2108), and split `h = q + r` with `q = Π h` and `r = (I − Π) h`, as in `eq:flux-defect`
(l.2117–2125). In Lean, `q = maxwellianProjection h` is a function of `x` alone, and `r` is
`fun p => h p - maxwellianProjection h p.1`. The `𝓗`-pairings are integrals over
`gaussianPhaseMeasure = M(y) dx dy` (l.1082–1094): `⟨f, g⟩_𝓗 = ∫ f g` and
`‖∇_y f‖²_𝓗 = ∫ |∇_y f|²`.

- `integral_norm_gradient_sub_maxwellianProjection_sq`: `‖∇_y r‖²_𝓗 = ‖∇_y h‖²_𝓗`, because `q`
  does not depend on `y` (l.2385–2391). It holds for every `h`, since the integrands agree at
  every point. With `−⟨Lh, h⟩_𝓗 = ‖∇_y h‖²_𝓗` (`neg_integral_ornsteinUhlenbeck_mul_self`,
  Gaussian integration by parts, graph node `ext:gaussian-ibp`, l.741–769) it gives the first
  display `−⟨Lh, h⟩_𝓗 = ‖∇_y h‖²_𝓗 = ‖∇_y r‖²_𝓗` of the step.
- `integral_mul_eq_integral_mul_sub_maxwellianProjection`: `⟨R, h⟩_𝓗 = ⟨R, r⟩_𝓗`
  (l.2392–2395), because `⟨R, q⟩_𝓗 = ⟨Π R, h⟩_𝓗 = 0` by the self-adjointness of `Π` on `𝓗`
  (`integral_maxwellianProjection_mul`, graph node `sec:approximation#Pi-orthogonal`,
  l.1106–1111).
- `inv_mul_integral_norm_gradient_sub_sq_add_eq`: the microscopic energy identity
  `eq:basic-microscopic-energy-identity` (l.2397–2408),
  `ε⁻¹ ‖∇_y r‖²_𝓗 + ∫ W q r M dx dy + ½ ∫ W r² M dx dy = −ε ⟨R, r⟩_𝓗`.

The energy identity takes the `𝓗`-inner product of the equation with `h` (l.2383–2384) and
substitutes the two identities above and the symmetric transport identity `eq:T-h-qr-r2`
(`integral_transportOperator_mul_self_eq_split`, graph node
`lem:basic-stationary-macro-micro#symmetric-transport`, l.2350–2380). The pairings
`⟨𝒯h, h⟩_𝓗` and `⟨Lh, h⟩_𝓗` converge because `h ∈ 𝒮_M`
(`integrable_transportOperator_mul_self`, `integrable_ornsteinUhlenbeck_mul_self`), and
`⟨R, h⟩_𝓗` and `⟨R, q⟩_𝓗` converge because `R`, `h` and `q` belong to `𝓗`
(`memLp_maxwellianProjection`). These are the polynomial velocity moment pairings on `𝒮_M` that
l.2135–2136 calls classical. The identity holds for every real `ε`: for `ε = 0`, where Lean sets
`0⁻¹ = 0`, the equation says `𝒯h = 0`, and the identity is `eq:T-h-qr-r2` with
`⟨𝒯h, h⟩_𝓗 = 0`. The source's standing assumption `ε > 0` is therefore not needed, and neither
is the normalization `∫ h M dx dy = 0` of `eq:stationary-pair-hypotheses`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## The two identities of the first display -/

/-- Subtracting a constant does not change the gradient. -/
private theorem gradient_fun_sub_const_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (c : ℝ) (x : F) :
    ∇ (fun y => f y - c) x = ∇ f x := by
  simp only [gradient, fderiv_sub_const]

/-- **`‖∇_y r‖²_𝓗 = ‖∇_y h‖²_𝓗`** (graph node `lem:basic-stationary-macro-micro#micro-energy`,
the equality `‖∇_y h‖²_𝓗 = ‖∇_y r‖²_𝓗` in the first display of Step 4, l.2385–2391 of
`main-ndim-projection.tex`): `r = h − q` with `q = Π h` independent of `y` (`eq:flux-defect`,
l.2117–2125), so `∇_y r = ∇_y h`. It holds for every `h`. -/
theorem integral_norm_gradient_sub_maxwellianProjection_sq (h : Vec n × Vec n → ℝ) :
    ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2 ∂gaussianPhaseMeasure =
      ∫ p, ‖∇ (fun y => h (p.1, y)) p.2‖ ^ 2 ∂gaussianPhaseMeasure := by
  simp only [gradient_fun_sub_const_eq]

/-- A function of `𝒮_M` belongs to `𝓗 = L²(M(y) dx dy)`. -/
private theorem memLp_of_memSM {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- **`⟨R, h⟩_𝓗 = ⟨R, r⟩_𝓗`** (graph node `lem:basic-stationary-macro-micro#micro-energy`, the
identity `⟨R, h⟩_𝓗 = ⟨R, r⟩_𝓗` in the first display of Step 4, l.2392–2395 of
`main-ndim-projection.tex`): for
`h, R ∈ 𝒮_M` with `Π R = 0` (`eq:stationary-pair-hypotheses`, l.2097–2108) and `r = h − Π h`
(`eq:flux-defect`, l.2117–2125), `⟨R, Π h⟩_𝓗 = ⟨Π R, h⟩_𝓗 = 0`, since `Π` is self-adjoint on
`𝓗` (graph node `sec:approximation#Pi-orthogonal`, l.1106–1111). -/
theorem integral_mul_eq_integral_mul_sub_maxwellianProjection {h R : Vec n × Vec n → ℝ}
    (hh : MemSM h) (hR : MemSM R) (hR0 : ∀ x, maxwellianProjection R x = 0) :
    ∫ p, R p * h p ∂gaussianPhaseMeasure =
      ∫ p, R p * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure := by
  have hhL := memLp_of_memSM hh
  have hRL := memLp_of_memSM hR
  have iRh : Integrable (fun p => R p * h p) gaussianPhaseMeasure := hRL.integrable_mul hhL
  have iRq : Integrable (fun p => R p * maxwellianProjection h p.1) gaussianPhaseMeasure :=
    hRL.integrable_mul (memLp_maxwellianProjection hhL)
  have hzero : ∫ p, R p * maxwellianProjection h p.1 ∂gaussianPhaseMeasure = 0 := by
    have hsa := integral_maxwellianProjection_mul hhL hRL
    simp only [hR0, mul_zero, integral_zero] at hsa
    rw [← hsa]
    exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  simp_rw [mul_sub]
  rw [integral_sub iRh iRq, hzero, sub_zero]

/-! ## The energy identity -/

/-- **The microscopic energy identity `eq:basic-microscopic-energy-identity`** (graph node
`lem:basic-stationary-macro-micro#micro-energy`, Step 4 of the proof of
`lem:basic-stationary-macro-micro`, l.2382–2408 of `main-ndim-projection.tex`): let `b` be
smooth, `ℤⁿ`-periodic and incompressible, and let `h, R ∈ 𝒮_M` satisfy `𝒯h − ε⁻¹ Lh = −εR` and
`Π R = 0` (`eq:stationary-pair-hypotheses`, l.2097–2108). With `q = Π h` and `r = h − q`
(`eq:flux-defect`, l.2117–2125) and the transport weight `W` of `eq:B-W-def` (l.1120–1124),
`ε⁻¹ ‖∇_y r‖²_𝓗 + ∫ W q r M dx dy + ½ ∫ W r² M dx dy = −ε ⟨R, r⟩_𝓗`. It holds for every real
`ε`. -/
theorem inv_mul_integral_norm_gradient_sub_sq_add_eq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {ε : ℝ}
    {h R : Vec n × Vec n → ℝ} (hh : MemSM h) (hR : MemSM R)
    (heq : ∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p)
    (hR0 : ∀ x, maxwellianProjection R x = 0) :
    ε⁻¹ * ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
          ∂gaussianPhaseMeasure
        + ∫ p, transportWeight b p * maxwellianProjection h p.1
            * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure
        + (1 / 2) * ∫ p, transportWeight b p * (h p - maxwellianProjection h p.1) ^ 2
            ∂gaussianPhaseMeasure =
      -ε * ∫ p, R p * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure := by
  have iT := integrable_transportOperator_mul_self hb hb_per hh
  have iL := integrable_ornsteinUhlenbeck_mul_self hh
  -- The `𝓗`-inner product of the equation with `h`.
  have hpt : (fun p => ε * (R p * h p)) = fun p =>
      ε⁻¹ * (ornsteinUhlenbeck h p * h p) - transportOperator b h p * h p := by
    funext p
    linear_combination (h p) * heq p
  have hint : ε * ∫ p, R p * h p ∂gaussianPhaseMeasure =
      ε⁻¹ * ∫ p, ornsteinUhlenbeck h p * h p ∂gaussianPhaseMeasure
        - ∫ p, transportOperator b h p * h p ∂gaussianPhaseMeasure := by
    rw [← integral_const_mul, hpt, integral_sub (iL.const_mul _) iT, integral_const_mul]
  have hsplit := integral_transportOperator_mul_self_eq_split hb hb_per hb_div hh
  rw [integral_norm_gradient_sub_maxwellianProjection_sq,
    ← integral_mul_eq_integral_mul_sub_maxwellianProjection hh hR hR0,
    ← neg_integral_ornsteinUhlenbeck_mul_self hh]
  linear_combination hint - hsplit

end StationaryKFP
