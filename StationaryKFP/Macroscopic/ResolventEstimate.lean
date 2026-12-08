/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev
import StationaryKFP.Calculus.Composition
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Macroscopic.CorrectedFlux
import StationaryKFP.Macroscopic.EnergyIdentity
import StationaryKFP.Macroscopic.Positivity
import StationaryKFP.Macroscopic.StationaryBounds
import StationaryKFP.Macroscopic.StationaryFlux
import StationaryKFP.Macroscopic.TestedEquation
import StationaryKFP.Macroscopic.WeightedDirichlet
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.L2NormIntegral
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.WeightedPoincare
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The smooth resolvent estimate

The smooth form of `lem:resolvent` (i) of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.1988–1997, proof l.2002–2078) and its
steps, for `n ≥ 2`, a smooth periodic divergence-free flow `b`, and smooth periodic `w` with
`∫ w = 0`. Here `𝓛_ε w = b·∇ₓw − ε G w = ∇ₓ·(F w) − ε Δₓw` (`eq:Leps-def`, l.686–692).
* `weakTransport_sub_mul_weakDiffusion_eq_integral` (consumer API, no graph node): the weak
  pairing of `𝓛_ε w` of `eq:weak-operators` (l.663–671) with a `C¹` periodic test function `θ`
  is the classical pairing `∫ θ 𝓛_ε w`, for every real `ε`.
* `weakTransport_sub_mul_weakDiffusion_self_eq` (`lem:resolvent#energy-identity`,
  l.2061–2069): `⟨b·∇ₓw, w⟩ = 0` and `⟨𝓛_ε w, w⟩ = ε ‖∇ₓw‖²_{L²} − (ε/2) ∫ (∇ₓ·c) w²`, in the
  weak and in the classical pairing, for every real `ε`.
* `exists_resolvent_weighted_poincare` (`lem:resolvent#weighted-poincare`,
  `eq:q-weighted-poincare`, l.2012–2029): `θ = w/u_ε ∈ H¹`, `∫ θ u_ε = 0` and
  `‖w‖_{L²} + ‖θ‖_{H¹} ≤ C_b ‖∇ₓθ‖_{L²(u_ε dx)}`.
* `exists_resolvent_weighted_estimate` (`lem:resolvent#weighted-L2`,
  `eq:Leps-resolvent-Hminus1`, l.2047–2058): the chain
  `ε ‖∇ₓθ‖²_{L²(u_ε)} ≤ S ‖θ‖_{H¹} ≤ C S ‖∇ₓθ‖_{L²(u_ε)}` and `‖w‖_{L²} ≤ C S/ε`, for every
  bound `S` of the pairings of `𝓛_ε w` with smooth periodic test functions.
* `exists_resolvent_gradient_estimate` (`lem:resolvent#gradient`, l.2060–2078, the core form
  (A)): with `s = S/ε`, `‖w‖²_{H¹} ≤ A_b ‖w‖²_{L²} + s ‖w‖_{H¹} ≤ A_b C_2² s² + ½ ‖w‖²_{H¹} + ½ s²`,
  hence `‖w‖_{H¹} ≤ C_R s` with `C_R = (2 A_b C_2² + 1)^{1/2}` (l.2078).
* `exists_h1Norm_le_mul_hMinusOneNorm` (`lem:resolvent`, conclusion (i),
  `eq:limit-H1-resolvent`, the node form (B)): `‖w‖_{H¹} ≤ (C_R/ε) ‖𝓛_ε w‖_{H⁻¹}`, with the frozen
  `h1Norm` and `hMinusOneNorm` and the weak operators of `eq:weak-operators`.
* `exists_resolvent_estimate_of_eq_neg_divergence` (the divergence form (C), the consumer form of
  (i) for `lem:basic-stationary-macro-micro#macro-bounds`, l.2345–2348): if `𝓛_ε w = −∇ₓ·D` for a
  `C¹` periodic field `D`, then `‖w‖_{H¹} ≤ (C_R/ε) ‖D‖_{L²}`.

**Route.** As in the source, Step 1 writes `w = u_ε θ`. The weighted Dirichlet identity
(`integral_mul_stationaryCorrectedOperator_mul`, the smooth case of
`eq:Leps-dirichlet-identity`) gives `ε ∫ u_ε |∇ₓθ|² = ∫ θ 𝓛_ε w`. The two-sided bounds
`lo ≤ u_ε ≤ hi` (`exists_stationary_bounds`) and the proved `C¹` clause of the weighted
Poincaré inequality (`exists_integral_sq_mul_le_weighted`, at `θ = w/u_ε`) give
`eq:q-weighted-poincare`. Step 2 is the energy identity: the weak pairing equals the classical one
(`divergence_correctedFlux` and the integration by parts
`integral_mul_divergence_eq_neg_integral_inner_gradient`), the transport term vanishes
(`weakTransport_self_eq_zero`), and `∫ w c·∇ₓw = −½ ∫ (∇ₓ·c) w²` by integration by parts
with `∇ₓ(w²) = 2 w ∇ₓw`. With `|∇ₓ·c| ≤ K` and `A_b = 1 + K/2`, the chain of l.2072–2076 and
absorption give `C_R`. The bound `S ≥ 0` follows from the hypothesis at the test function `1`.
The node form (B) splits on `‖𝓛_ε w‖_{H⁻¹} = ∞`; otherwise it is (A) with `S = ‖𝓛_ε w‖_{H⁻¹}`, by
the weak–classical bridge and the `H⁻¹–H¹` duality
(`abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le`, with `weakTransport_const_mul` and
`weakDiffusion_const_mul`). The divergence form (C) is (A) with `S = ‖D‖_{L²}`: integration by
parts gives `∫ θ 𝓛_ε w = ∫ D·∇ₓθ`, then Cauchy–Schwarz. Several helpers of the proofs are public
lemmas of `Torus/SobolevBridges`.


**The solution `u_ε`.** The normalized smooth solution of `eq:stationary-approx` enters as
`hu : IsCorrectedStationaryDensity b ε u`. Its smoothness and periodicity are part of the frozen
solution class `IsCorrectedStationaryDensity` (`Defs`), its positivity is the proved
`IsCorrectedStationaryDensity.pos`, and its two-sided bounds are
`exists_stationary_bounds`. The steps `#weighted-poincare` and `#weighted-L2` are stated for
`u_ε` itself, so there `hu` is the source's own hypothesis. The forms (A), (B) and (C) carry the
weight premise `∀ u, IsCorrectedStationaryDensity b ε u → …`, right after `∀ ε, 0 < ε →`: the
proof divides by the solution at the same `ε` (`θ = w/u_ε`, l.2012–2016), which the statement
of (i) does not mention. The premise is discharged by the roots' own hypotheses (Theorems 1.1 and
1.2 (a) quantify over `u`) or by the existence of `u_ε`. The solution is used only as
this weight. Nothing here assumes the Krein–Rutman theorem, the strong maximum principle,
elliptic regularity, or the existence or uniqueness of the solution.

**Ranges and constants.** The two-sided bounds are uniform in `ε > 0`, so every constant is chosen
before `ε`, `u` and `w`, depends only on `n` and `b`, and every resolvent target holds for every
`ε > 0` (the source has `0 < ε ≤ 1`; no step needs `ε ≤ 1`). The two identities hold for every
real `ε`.

**Smooth functions first (ruling R6).** The targets are stated for smooth periodic `w`, the class
of every use on the path of Theorems 1.1 and 1.2 (`w = Π h`). The `H¹` forms of (A), (B) and of
the steps are in `Macroscopic/ResolventEstimateH1`. Here `ext:sobolev-product-rule-H1` is not
consumed, and `ext:weighted-poincare-torus` is used only through its proved `C¹` clause.

**Norms.** The steps and the forms (A) and (C) use real integrals over `torusVolume`:
`‖w‖²_{H¹} = ∫ w² + ∫ |∇ₓw|²`, `‖w‖_{H¹}` its `Real.sqrt`, and `‖∇ₓθ‖²_{L²(u dx)} = ∫ u |∇ₓθ|²`.
The node form (B) uses the frozen `h1Norm` and `hMinusOneNorm`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### Real-number algebra -/

/-- If `a e² ≤ c e` with `a > 0`, `e ≥ 0` and `c ≥ 0`, then `e ≤ c/a`. -/
private theorem le_div_of_mul_sq_le_mul {a e c : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hc : 0 ≤ c)
    (h : a * e ^ 2 ≤ c * e) : e ≤ c / a := by
  rcases he.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact div_nonneg hc ha.le
  · rw [le_div_iff₀ ha]
    have h' : a * e * e ≤ c * e :=
      calc a * e * e = a * e ^ 2 := by ring
        _ ≤ c * e := h
    calc e * a = a * e := mul_comm e a
      _ ≤ c := le_of_mul_le_mul_right h' hpos

/-- The real algebra of Step 1 of the proof of `lem:resolvent` (l.2047–2058): from
`√W + √H ≤ C_b √E` and `ε E ≤ S √H`, with `ε > 0` and `S ≥ 0`, follow
`S √H ≤ (C_b + C_b²) S √E` and `√W ≤ (C_b + C_b²) S/ε`. -/
private theorem sqrt_bounds_of_weighted_poincare {ε S Cp E W H : ℝ} (hε : 0 < ε) (hS0 : 0 ≤ S)
    (hCp : 0 < Cp) (hE0 : 0 ≤ E)
    (hP : Real.sqrt W + Real.sqrt H ≤ Cp * Real.sqrt E) (hD : ε * E ≤ S * Real.sqrt H) :
    S * Real.sqrt H ≤ (Cp + Cp ^ 2) * S * Real.sqrt E ∧
      Real.sqrt W ≤ (Cp + Cp ^ 2) / ε * S := by
  have hW := Real.sqrt_nonneg W
  have hH := Real.sqrt_nonneg H
  have he := Real.sqrt_nonneg E
  have hHle : Real.sqrt H ≤ Cp * Real.sqrt E := by linarith
  have hWle : Real.sqrt W ≤ Cp * Real.sqrt E := by linarith
  have hC1 : Cp ≤ Cp + Cp ^ 2 := le_add_of_nonneg_right (sq_nonneg Cp)
  have hC2 : Cp ^ 2 ≤ Cp + Cp ^ 2 := le_add_of_nonneg_left hCp.le
  refine ⟨?_, ?_⟩
  · calc S * Real.sqrt H ≤ S * ((Cp + Cp ^ 2) * Real.sqrt E) :=
          mul_le_mul_of_nonneg_left (hHle.trans (mul_le_mul_of_nonneg_right hC1 he)) hS0
      _ = (Cp + Cp ^ 2) * S * Real.sqrt E := by ring
  · have h1 : ε * Real.sqrt E ^ 2 ≤ S * Cp * Real.sqrt E := by
      rw [Real.sq_sqrt hE0]
      calc ε * E ≤ S * Real.sqrt H := hD
        _ ≤ S * (Cp * Real.sqrt E) := mul_le_mul_of_nonneg_left hHle hS0
        _ = S * Cp * Real.sqrt E := by ring
    have h2 : Real.sqrt E ≤ S * Cp / ε :=
      le_div_of_mul_sq_le_mul hε he (mul_nonneg hS0 hCp.le) h1
    calc Real.sqrt W ≤ Cp * Real.sqrt E := hWle
      _ ≤ Cp * (S * Cp / ε) := mul_le_mul_of_nonneg_left h2 hCp.le
      _ = Cp ^ 2 / ε * S := by ring
      _ ≤ (Cp + Cp ^ 2) / ε * S :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC2 hε.le) hS0

/-- The real algebra of Step 2 of the proof of `lem:resolvent` (l.2070–2078). Write
`W = ‖w‖²_{L²}`, `G = ‖∇ₓw‖²_{L²}`, `Q = ∫ (∇ₓ·c) w²` and `s = S/ε`. From the tested energy
identity `ε G − (ε/2) Q ≤ S ‖w‖_{H¹}`, `Q ≤ K W` and `√W ≤ C_2 s` follow, with
`A_b = 1 + K/2`, the two inequalities of l.2072–2076 and `‖w‖_{H¹} ≤ (2 A_b C_2² + 1)^{1/2} s`. -/
private theorem gradient_chain_of_energy_bound {ε S K C₂ W G Q : ℝ} (hε : 0 < ε) (hS0 : 0 ≤ S)
    (hK0 : 0 ≤ K) (hW0 : 0 ≤ W) (hG0 : 0 ≤ G)
    (hE : ε * G - ε / 2 * Q ≤ S * Real.sqrt (W + G)) (hQ : Q ≤ K * W)
    (hWs : Real.sqrt W ≤ C₂ / ε * S) :
    W + G ≤ (1 + K / 2) * W + S / ε * Real.sqrt (W + G) ∧
      (1 + K / 2) * W + S / ε * Real.sqrt (W + G) ≤
        (1 + K / 2) * C₂ ^ 2 * (S / ε) ^ 2 + (W + G) / 2 + (S / ε) ^ 2 / 2 ∧
      Real.sqrt (W + G) ≤ Real.sqrt (2 * (1 + K / 2) * C₂ ^ 2 + 1) / ε * S := by
  set s := S / ε with hs
  set N := Real.sqrt (W + G)
  have hs0 : 0 ≤ s := div_nonneg hS0 hε.le
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = W + G := Real.sq_sqrt (add_nonneg hW0 hG0)
  have hεs : ε * s = S := mul_div_cancel₀ S hε.ne'
  -- The first inequality: `G ≤ s N + (K/2) W`, from the energy identity.
  have h1 : W + G ≤ (1 + K / 2) * W + s * N := by
    have hQ' : ε / 2 * Q ≤ ε / 2 * (K * W) := mul_le_mul_of_nonneg_left hQ (by positivity)
    have hG : G ≤ s * N + K / 2 * W := by
      refine le_of_mul_le_mul_left ?_ hε
      calc ε * G ≤ S * N + ε / 2 * (K * W) := by linarith
        _ = ε * (s * N + K / 2 * W) := by rw [← hεs]; ring
    linarith
  -- The second inequality: `W ≤ C_2² s²` and `s N ≤ (s² + N²)/2`.
  have hWs' : W ≤ C₂ ^ 2 * s ^ 2 := by
    have h : Real.sqrt W ≤ C₂ * s := hWs.trans_eq (by rw [hs]; ring)
    calc W = Real.sqrt W ^ 2 := (Real.sq_sqrt hW0).symm
      _ ≤ (C₂ * s) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg W) h 2
      _ = C₂ ^ 2 * s ^ 2 := by ring
  have h2 : (1 + K / 2) * W + s * N ≤
      (1 + K / 2) * C₂ ^ 2 * s ^ 2 + (W + G) / 2 + s ^ 2 / 2 := by
    have hA : (1 + K / 2) * W ≤ (1 + K / 2) * C₂ ^ 2 * s ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hWs' (by positivity)
    have hsN := two_mul_le_add_sq s N
    rw [hN2] at hsN
    linarith
  -- Absorbing `½ ‖w‖²_{H¹}`.
  have h3 : N ≤ Real.sqrt (2 * (1 + K / 2) * C₂ ^ 2 + 1) / ε * S := by
    have hfin : N ^ 2 ≤ (2 * (1 + K / 2) * C₂ ^ 2 + 1) * s ^ 2 := by
      have e : (2 * (1 + K / 2) * C₂ ^ 2 + 1) * s ^ 2 =
          2 * ((1 + K / 2) * C₂ ^ 2 * s ^ 2) + s ^ 2 := by ring
      rw [e, hN2]
      linarith
    calc N = Real.sqrt (N ^ 2) := (Real.sqrt_sq hN0).symm
      _ ≤ Real.sqrt ((2 * (1 + K / 2) * C₂ ^ 2 + 1) * s ^ 2) := Real.sqrt_le_sqrt hfin
      _ = Real.sqrt (2 * (1 + K / 2) * C₂ ^ 2 + 1) * s := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs0]
      _ = Real.sqrt (2 * (1 + K / 2) * C₂ ^ 2 + 1) / ε * S := by rw [hs]; ring
  exact ⟨h1, h2, h3⟩

/-! ### Two facts used by the resolvent forms -/

/-- A bound `S` of the pairings `|∫ θ 𝓛_ε w| ≤ S ‖θ‖_{H¹}` with all smooth periodic `θ` is
nonnegative: test with `θ = 1`, whose `H¹` norm on the cell is `1`. -/
private theorem nonneg_of_forall_abs_integral_mul_le {b : Vec n → Vec n} {ε : ℝ}
    {w : Vec n → ℝ} {S : ℝ}
    (hS : ∀ θ : Vec n → ℝ, ContDiff ℝ ∞ θ → IsPeriodic θ →
      |∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
        S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume)) :
    0 ≤ S := by
  have : IsProbabilityMeasure (torusVolume : Measure (Vec n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  have h1 : |∫ x, (1 : ℝ) * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
      S * Real.sqrt (∫ _x : Vec n, (1 : ℝ) ^ 2 ∂torusVolume
        + ∫ x, ‖∇ (fun _ : Vec n => (1 : ℝ)) x‖ ^ 2 ∂torusVolume) :=
    hS (fun _ => 1) contDiff_const fun _ _ => rfl
  have e : ∫ _x : Vec n, (1 : ℝ) ^ 2 ∂torusVolume
      + ∫ x, ‖∇ (fun _ : Vec n => (1 : ℝ)) x‖ ^ 2 ∂torusVolume = 1 := by
    simp [gradient_fun_const]
  rw [e, Real.sqrt_one, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- `∇ₓ·c` is bounded, since it is continuous and periodic (the norm `‖∇ₓ·c‖_{L^∞}` in `A_b`,
l.2070). -/
private theorem exists_abs_divergence_acceleration_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |divergence (acceleration b) x| ≤ K := by
  obtain ⟨K, hK⟩ := (isPeriodic_divergence hb_per.isPeriodic_acceleration).exists_norm_le
    (continuous_divergence ((contDiff_acceleration hb).of_le (by simp)))
  exact ⟨K, (norm_nonneg _).trans (hK 0), fun x => (Real.norm_eq_abs _).symm.trans_le (hK x)⟩

/-! ### The weak pairing and the energy identity -/

/-- **The weak pairing of `𝓛_ε w` is the classical one** (consumer API of `lem:resolvent`, used by
`#energy-identity` and the node form; `eq:weak-operators`, l.663–671, `eq:Leps-def`, l.686–692): for
smooth periodic `w` and a `C¹` periodic test function `θ`,
`⟨b·∇ₓw, θ⟩ − ε ⟨G w, θ⟩ = ∫_{𝕋ⁿ} θ 𝓛_ε w dx`, for every real `ε`. -/
theorem weakTransport_sub_mul_weakDiffusion_eq_integral {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (ε : ℝ) {w θ : Vec n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsPeriodic w) (hθ : ContDiff ℝ 1 θ)
    (hθ_per : IsPeriodic θ) :
    weakTransport b w θ (∇ θ) - ε * weakDiffusion b w (∇ w) θ (∇ θ) =
      ∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume := by
  have hJ := contDiff_correctedFlux hb ε hw
  have hJ_per := isPeriodic_correctedFlux hb_per ε hw_per
  -- `𝓛_ε w = ∇ₓ·J` with `J = F w − ε ∇ₓw`; integrate by parts against `θ`.
  have e1 : (fun x => θ x * stationaryCorrectedOperator b ε w x) =
      fun x => θ x * divergence (correctedFlux b ε w) x :=
    funext fun x => by rw [divergence_correctedFlux hb ε hw x]
  rw [e1, integral_mul_divergence_eq_neg_integral_inner_gradient hθ hθ_per
    (hJ.of_le (by simp)) hJ_per]
  have hgθ : Continuous (∇ θ) := continuous_gradient hθ
  have hgw : Continuous (∇ w) := continuous_gradient (hw.of_le (by simp))
  have hc : Continuous (acceleration b) := (contDiff_acceleration hb).continuous
  have i1 : Integrable (fun x => w x * ⟪b x, ∇ θ x⟫) torusVolume :=
    integrable_torusVolume_of_continuous (hw.continuous.mul (hb.continuous.inner hgθ))
  have i2 : Integrable (fun x => ⟪∇ w x + w x • acceleration b x, ∇ θ x⟫) torusVolume :=
    integrable_torusVolume_of_continuous ((hgw.add (hw.continuous.smul hc)).inner hgθ)
  have hpt : ∀ x, ⟪correctedFlux b ε w x, ∇ θ x⟫ =
      w x * ⟪b x, ∇ θ x⟫ - ε * ⟪∇ w x + w x • acceleration b x, ∇ θ x⟫ := fun x => by
    show ⟪w x • (b x - ε • acceleration b x) - ε • ∇ w x, ∇ θ x⟫ = _
    simp only [smul_sub, inner_sub_left, inner_add_left, real_inner_smul_left, smul_smul]
    ring
  change -∫ x, w x * ⟪b x, ∇ θ x⟫ ∂torusVolume
      - ε * -∫ x, ⟪∇ w x + w x • acceleration b x, ∇ θ x⟫ ∂torusVolume = _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub i1 (i2.const_mul ε),
    integral_const_mul]
  ring

/-- **The energy identity** (graph node `lem:resolvent#energy-identity`, l.2061–2069), for smooth
periodic `w` and every real `ε`: the transport contribution `⟨b·∇ₓw, w⟩` vanishes, and
`⟨𝓛_ε w, w⟩ = ε ‖∇ₓw‖²_{L²} − (ε/2) ∫ (∇ₓ·c) w² dx`, both for the weak pairing of
`eq:weak-operators` and for the classical pairing `∫ w 𝓛_ε w`. -/
theorem weakTransport_sub_mul_weakDiffusion_self_eq {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (ε : ℝ) {w : Vec n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsPeriodic w) :
    weakTransport b w w (∇ w) = 0 ∧
      weakTransport b w w (∇ w) - ε * weakDiffusion b w (∇ w) w (∇ w) =
        ε * ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume
          - ε / 2 * ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume ∧
      ∫ x, w x * stationaryCorrectedOperator b ε w x ∂torusVolume =
        ε * ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume
          - ε / 2 * ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume := by
  have h0 := weakTransport_self_eq_zero hb hb_per hb_div hw hw_per
  have hgw : Continuous (∇ w) := continuous_gradient (hw.of_le (by simp))
  have hc : ContDiff ℝ ∞ (acceleration b) := contDiff_acceleration hb
  have hc_per : IsPeriodic (acceleration b) := hb_per.isPeriodic_acceleration
  -- The `c` term: `∫ w² ∇ₓ·c = −∫ c·∇ₓ(w²) = −2 ∫ w c·∇ₓw`.
  have hsq : ContDiff ℝ 1 fun x => w x ^ 2 := (hw.pow 2).of_le (by simp)
  have hsq_per : IsPeriodic fun x => w x ^ 2 := fun z x => by
    show w (x + latticeVec z) ^ 2 = w x ^ 2
    rw [hw_per z x]
  have hIBP : ∫ x, w x ^ 2 * divergence (acceleration b) x ∂torusVolume =
      -∫ x, ⟪acceleration b x, ∇ (fun y => w y ^ 2) x⟫ ∂torusVolume :=
    integral_mul_divergence_eq_neg_integral_inner_gradient hsq hsq_per (hc.of_le (by simp))
      hc_per
  have hgrad : ∀ x, ∇ (fun y => w y ^ 2) x = (2 * w x) • ∇ w x := fun x => by
    have hd : DifferentiableAt ℝ w x := (hw.differentiable (by simp)) x
    have hΦ : HasDerivAt (fun s : ℝ => s ^ 2) (2 * w x) (w x) := by
      simpa using hasDerivAt_pow 2 (w x)
    rw [gradient_comp (Φ := fun s : ℝ => s ^ 2) hΦ.differentiableAt hd, hΦ.deriv]
  have hpt2 : ∀ x, ⟪acceleration b x, ∇ (fun y => w y ^ 2) x⟫ =
      2 * (w x * ⟪acceleration b x, ∇ w x⟫) := fun x => by
    rw [hgrad x, real_inner_smul_right, mul_assoc]
  have key : ∫ x, w x * ⟪acceleration b x, ∇ w x⟫ ∂torusVolume =
      -(1 / 2) * ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_const_mul] at hIBP
    have e2 : ∫ x, w x ^ 2 * divergence (acceleration b) x ∂torusVolume =
        ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    rw [e2] at hIBP
    linarith
  -- The weak pairing.
  have i1 : Integrable (fun x => ‖∇ w x‖ ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hgw.norm.pow 2)
  have i2 : Integrable (fun x => w x * ⟪acceleration b x, ∇ w x⟫) torusVolume :=
    integrable_torusVolume_of_continuous (hw.continuous.mul (hc.continuous.inner hgw))
  have hpt : ∀ x, ⟪∇ w x + w x • acceleration b x, ∇ w x⟫ =
      ‖∇ w x‖ ^ 2 + w x * ⟪acceleration b x, ∇ w x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hweak : weakTransport b w w (∇ w) - ε * weakDiffusion b w (∇ w) w (∇ w) =
      ε * ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume
        - ε / 2 * ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume := by
    rw [h0, zero_sub]
    change -(ε * -∫ x, ⟪∇ w x + w x • acceleration b x, ∇ w x⟫ ∂torusVolume) = _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i1 i2, key]
    ring
  refine ⟨h0, hweak, ?_⟩
  -- The classical pairing, by the weak–classical bridge with `θ = w`.
  rw [← weakTransport_sub_mul_weakDiffusion_eq_integral hb hb_per ε hw hw_per
    (hw.of_le (by simp)) hw_per]
  exact hweak

/-! ### Step 1: the weighted Poincaré inequality and the weighted `L²` bound -/

/-- **The substitution `w = u_ε θ` and the weighted Poincaré bound** (graph node
`lem:resolvent#weighted-poincare`, `eq:q-weighted-poincare`, l.2012–2029): for `n ≥ 2` there is
`C_b > 0`, depending only on `n` and `b`, such that for every `ε > 0`, the normalized smooth
solution `u` of `eq:stationary-approx` and every smooth periodic `w` with `∫ w = 0`, the quotient
`θ = w/u` lies in `H¹(𝕋ⁿ)`, `∫ θ u = ∫ w = 0`, and
`‖w‖_{L²} + ‖θ‖_{H¹} ≤ C_b ‖∇ₓθ‖_{L²(u dx)}`. -/
theorem exists_resolvent_weighted_poincare (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w → ∫ x, w x ∂torusVolume = 0 →
        IsPeriodicH1With (fun x => w x / u x) (∇ fun x => w x / u x) ∧
        ∫ x, w x / u x * u x ∂torusVolume = 0 ∧
        Real.sqrt (∫ x, w x ^ 2 ∂torusVolume)
            + Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) ≤
          C * Real.sqrt (∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) := by
  obtain ⟨lo, hi, hlo, hlohi, hbd⟩ := exists_stationary_bounds hn hb hb_per hb_div
  obtain ⟨CP, hCP0, hCP⟩ := exists_integral_sq_mul_le_weighted (n := n)
  have hhi : 0 < hi := hlo.trans hlohi
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = hi / lo * CP := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine ⟨Real.sqrt (hi * K₁) + Real.sqrt (lo⁻¹ * (K₁ + 1)),
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro ε hε u hu w hw hw_per hw0
  have hbu := (hbd ε hε u hu).1
  have hupos : ∀ x, 0 < u x := fun x => IsCorrectedStationaryDensity.pos hb hb_per hε hu x
  have hne : ∀ x, u x ≠ 0 := fun x => (hupos x).ne'
  have hθ : ContDiff ℝ ∞ fun x => w x / u x := hw.fun_div hu.1 hne
  have hθ1 : ContDiff ℝ 1 fun x => w x / u x := hθ.of_le (by simp)
  have hθ_per : IsPeriodic fun x => w x / u x := fun z x => by
    show w (x + latticeVec z) / u (x + latticeVec z) = w x / u x
    rw [hw_per z x, hu.2.1 z x]
  have hθu : ∫ x, w x / u x * u x ∂torusVolume = 0 := by
    rw [← hw0]
    exact integral_congr_ae (ae_of_all _ fun x => div_mul_cancel₀ (w x) (hne x))
  refine ⟨isPeriodicH1With_gradient hθ1 hθ_per, hθu, ?_⟩
  have hgθ : Continuous (∇ fun y => w y / u y) := continuous_gradient hθ1
  -- The `C¹` clause of the weighted Poincaré inequality, at `θ = w/u`.
  have hWP : ∫ x, (w x / u x) ^ 2 * u x ∂torusVolume ≤
      K₁ * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume := by
    have h : ∫ x, (w x / u x) ^ 2 * u x ∂torusVolume ≤
        hi / lo * CP * ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 * u x ∂torusVolume :=
      hCP lo hi u (fun x => w x / u x) hlo hu.1.continuous.aestronglyMeasurable
        (ae_of_all _ hbu) hθ1 hθu
    have hcomm : ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 * u x ∂torusVolume =
        ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rwa [← hK₁, hcomm] at h
  have iθ2 : Integrable (fun x => (w x / u x) ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hθ.continuous.pow 2)
  have iθ2u : Integrable (fun x => (w x / u x) ^ 2 * u x) torusVolume :=
    integrable_torusVolume_of_continuous ((hθ.continuous.pow 2).mul hu.1.continuous)
  have igθ : Integrable (fun x => ‖∇ (fun y => w y / u y) x‖ ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hgθ.norm.pow 2)
  have igθu : Integrable (fun x => u x * ‖∇ (fun y => w y / u y) x‖ ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hu.1.continuous.mul (hgθ.norm.pow 2))
  have iw2 : Integrable (fun x => w x ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hw.continuous.pow 2)
  -- `lo ≤ u` passes the weighted norms to the unweighted ones.
  have h1 : ∫ x, (w x / u x) ^ 2 ∂torusVolume ≤
      lo⁻¹ * ∫ x, (w x / u x) ^ 2 * u x ∂torusVolume := by
    rw [← integral_const_mul]
    refine integral_mono iθ2 (iθ2u.const_mul _) fun x => ?_
    show (w x / u x) ^ 2 ≤ lo⁻¹ * ((w x / u x) ^ 2 * u x)
    rw [← div_eq_inv_mul, le_div_iff₀ hlo]
    exact mul_le_mul_of_nonneg_left (hbu x).1 (sq_nonneg _)
  have h2 : ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume ≤
      lo⁻¹ * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume := by
    rw [← integral_const_mul]
    refine integral_mono igθ (igθu.const_mul _) fun x => ?_
    show ‖∇ (fun y => w y / u y) x‖ ^ 2 ≤ lo⁻¹ * (u x * ‖∇ (fun y => w y / u y) x‖ ^ 2)
    rw [← div_eq_inv_mul, le_div_iff₀ hlo, mul_comm (u x)]
    exact mul_le_mul_of_nonneg_left (hbu x).1 (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hWP (inv_nonneg.2 hlo.le)
  have hH : ∫ x, (w x / u x) ^ 2 ∂torusVolume
        + ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume ≤
      lo⁻¹ * (K₁ + 1) * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume := by
    linarith
  -- `u ≤ hi` bounds `‖w‖²_{L²} = ∫ u θ² u`.
  have hw2 : ∫ x, w x ^ 2 ∂torusVolume ≤
      hi * K₁ * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume := by
    calc ∫ x, w x ^ 2 ∂torusVolume ≤ ∫ x, hi * ((w x / u x) ^ 2 * u x) ∂torusVolume := by
          refine integral_mono iw2 (iθ2u.const_mul hi) fun x => ?_
          have hwx : w x ^ 2 = u x * ((w x / u x) ^ 2 * u x) :=
            calc w x ^ 2 = (u x * (w x / u x)) ^ 2 := by rw [mul_div_cancel₀ (w x) (hne x)]
              _ = u x * ((w x / u x) ^ 2 * u x) := by ring
          show w x ^ 2 ≤ hi * ((w x / u x) ^ 2 * u x)
          rw [hwx]
          exact mul_le_mul_of_nonneg_right (hbu x).2 (mul_nonneg (sq_nonneg _) (hupos x).le)
      _ = hi * ∫ x, (w x / u x) ^ 2 * u x ∂torusVolume := integral_const_mul _ _
      _ ≤ hi * (K₁ * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) :=
          mul_le_mul_of_nonneg_left hWP hhi.le
      _ = hi * K₁ * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume := by ring
  generalize ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume = E at hw2 hH ⊢
  calc Real.sqrt (∫ x, w x ^ 2 ∂torusVolume)
        + Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
          + ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume)
      ≤ Real.sqrt (hi * K₁ * E) + Real.sqrt (lo⁻¹ * (K₁ + 1) * E) :=
        add_le_add (Real.sqrt_le_sqrt hw2) (Real.sqrt_le_sqrt hH)
    _ = (Real.sqrt (hi * K₁) + Real.sqrt (lo⁻¹ * (K₁ + 1))) * Real.sqrt E := by
        rw [Real.sqrt_mul (show 0 ≤ hi * K₁ by positivity) E,
          Real.sqrt_mul (show 0 ≤ lo⁻¹ * (K₁ + 1) by positivity) E, add_mul]

/-- **Step 1 of the proof of `lem:resolvent`: the weighted `L²` bound** (graph node
`lem:resolvent#weighted-L2`, `eq:Leps-resolvent-Hminus1`, l.2047–2058, proof l.2006–2058): for
`n ≥ 2` there is `C > 0` (the source's `C_b` and `C_2`), depending only on `n` and `b`, such that
for every `ε > 0`, the normalized smooth solution `u` of `eq:stationary-approx`, every smooth
periodic `w` with `∫ w = 0`, and every `S` that bounds the pairings `|∫ θ 𝓛_ε w| ≤ S ‖θ‖_{H¹}`
with all smooth periodic `θ` (the source's `S = ‖𝓛_ε w‖_{H⁻¹}` is one such bound), the quotient
`θ = w/u` satisfies `ε ‖∇ₓθ‖²_{L²(u dx)} ≤ S ‖θ‖_{H¹} ≤ C S ‖∇ₓθ‖_{L²(u dx)}`, and
`‖w‖_{L²} ≤ C s` with `s = S/ε`. -/
theorem exists_resolvent_weighted_estimate (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w → ∫ x, w x ∂torusVolume = 0 →
      ∀ S : ℝ, (∀ θ : Vec n → ℝ, ContDiff ℝ ∞ θ → IsPeriodic θ →
          |∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
            S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume)) →
        ε * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume ≤
            S * Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) ∧
          S * Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
              + ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) ≤
            C * S * Real.sqrt (∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) ∧
          Real.sqrt (∫ x, w x ^ 2 ∂torusVolume) ≤ C / ε * S := by
  obtain ⟨Cp, hCp, hP⟩ := exists_resolvent_weighted_poincare hn hb hb_per hb_div
  refine ⟨Cp + Cp ^ 2, by positivity, ?_⟩
  intro ε hε u hu w hw hw_per hw0 S hS
  have hS0 : 0 ≤ S := nonneg_of_forall_abs_integral_mul_le hS
  have hupos : ∀ x, 0 < u x := fun x => IsCorrectedStationaryDensity.pos hb hb_per hε hu x
  have hne : ∀ x, u x ≠ 0 := fun x => (hupos x).ne'
  have hθ : ContDiff ℝ ∞ fun x => w x / u x := hw.fun_div hu.1 hne
  have hθ_per : IsPeriodic fun x => w x / u x := fun z x => by
    show w (x + latticeVec z) / u (x + latticeVec z) = w x / u x
    rw [hw_per z x, hu.2.1 z x]
  -- The weighted Dirichlet identity at `θ = w/u`, with `u θ = w`.
  have hprod : (fun y => u y * (w y / u y)) = w :=
    funext fun y => mul_div_cancel₀ (w y) (hne y)
  have hD : ∫ x, w x / u x * stationaryCorrectedOperator b ε (fun y => u y * (w y / u y)) x
      ∂torusVolume = ε * ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume :=
    integral_mul_stationaryCorrectedOperator_mul hb hb_per ε hu.1 hu.2.1 hu.2.2.1 hθ hθ_per
  rw [hprod] at hD
  have hSθ : |∫ x, w x / u x * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
      S * Real.sqrt (∫ x, (w x / u x) ^ 2 ∂torusVolume
        + ∫ x, ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume) := hS _ hθ hθ_per
  rw [hD] at hSθ
  have h1 := (le_abs_self _).trans hSθ
  have hE0 : 0 ≤ ∫ x, u x * ‖∇ (fun y => w y / u y) x‖ ^ 2 ∂torusVolume :=
    integral_nonneg fun x => mul_nonneg (hupos x).le (sq_nonneg _)
  obtain ⟨h2, h3⟩ := sqrt_bounds_of_weighted_poincare hε hS0 hCp hE0
    (hP ε hε u hu w hw hw_per hw0).2.2 h1
  exact ⟨h1, h2, h3⟩

/-! ### Step 2: the gradient, and the three forms of the resolvent estimate -/

/-- **Step 2 of the proof of `lem:resolvent`: gradient recovery, the core form (A)** (graph node
`lem:resolvent#gradient`, l.2060–2078): for `n ≥ 2` there are `A_b, C_2 ≥ 0`, depending only on
`n` and `b`, such that for every `ε > 0`, every normalized smooth solution `u` of
`eq:stationary-approx` (the weight premise), every smooth periodic `w` with `∫ w = 0`, and every
`S` that bounds the pairings `|∫ θ 𝓛_ε w| ≤ S ‖θ‖_{H¹}` with all smooth periodic `θ`, writing
`s = S/ε`: `‖w‖²_{H¹} ≤ A_b ‖w‖²_{L²} + s ‖w‖_{H¹} ≤ A_b C_2² s² + ½ ‖w‖²_{H¹} + ½ s²`, hence
`‖w‖_{H¹} ≤ C_R s` with `C_R = (2 A_b C_2² + 1)^{1/2}` (l.2078). -/
theorem exists_resolvent_gradient_estimate (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ A C₂ : ℝ, 0 ≤ A ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ,
      IsCorrectedStationaryDensity b ε u →
      ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w → ∫ x, w x ∂torusVolume = 0 →
      ∀ S : ℝ, (∀ θ : Vec n → ℝ, ContDiff ℝ ∞ θ → IsPeriodic θ →
          |∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
            S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume)) →
        ∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume ≤
            A * ∫ x, w x ^ 2 ∂torusVolume
              + S / ε * Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ∧
          A * ∫ x, w x ^ 2 ∂torusVolume
              + S / ε * Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ≤
            A * C₂ ^ 2 * (S / ε) ^ 2
              + (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) / 2
              + (S / ε) ^ 2 / 2 ∧
          Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ≤
            Real.sqrt (2 * A * C₂ ^ 2 + 1) / ε * S := by
  obtain ⟨C₂, hC₂, hWL⟩ := exists_resolvent_weighted_estimate hn hb hb_per hb_div
  obtain ⟨K, hK0, hK⟩ := exists_abs_divergence_acceleration_le hb hb_per
  have hcdiv : Continuous (divergence (acceleration b)) :=
    continuous_divergence ((contDiff_acceleration hb).of_le (by simp))
  refine ⟨1 + K / 2, C₂, by positivity, hC₂.le, ?_⟩
  intro ε hε u hu w hw hw_per hw0 S hS
  have hS0 : 0 ≤ S := nonneg_of_forall_abs_integral_mul_le hS
  -- `‖w‖_{L²} ≤ C_2 s`, from Step 1.
  have hWs := (hWL ε hε u hu w hw hw_per hw0 S hS).2.2
  -- The energy identity, tested against `w` itself.
  have hSw := hS w hw hw_per
  rw [(weakTransport_sub_mul_weakDiffusion_self_eq hb hb_per hb_div ε hw hw_per).2.2] at hSw
  have iw2 : Integrable (fun x => w x ^ 2) torusVolume :=
    integrable_torusVolume_of_continuous (hw.continuous.pow 2)
  have hQ : ∫ x, divergence (acceleration b) x * w x ^ 2 ∂torusVolume ≤
      K * ∫ x, w x ^ 2 ∂torusVolume := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_torusVolume_of_continuous
      (hcdiv.mul (hw.continuous.pow 2))) (iw2.const_mul K) fun x => ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hK x)) (sq_nonneg _)
  exact gradient_chain_of_energy_bound hε hS0 hK0 (integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _) ((le_abs_self _).trans hSw) hQ hWs

/-- **The resolvent estimate `eq:limit-H1-resolvent`, node form (B)** (graph node
`lem:resolvent`, conclusion (i), l.1988–1997, proof l.2002–2078), for smooth `w`: for `n ≥ 2`
there is `C_R > 0`, depending only on `n` and `b`, such that for every `ε > 0`, every normalized
smooth solution `u` of `eq:stationary-approx` (the weight premise) and every smooth periodic `w`
with `∫ w = 0`, `‖w‖_{H¹} ≤ (C_R/ε) ‖𝓛_ε w‖_{H⁻¹}`, where `𝓛_ε w = b·∇ₓw − ε G w` acts on
`H¹(𝕋ⁿ)` through the weak operators of `eq:weak-operators`. -/
theorem exists_h1Norm_le_mul_hMinusOneNorm (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ w : Vec n → ℝ, ContDiff ℝ ∞ w → IsPeriodic w → ∫ x, w x ∂torusVolume = 0 →
        h1Norm w (∇ w) ≤ ENNReal.ofReal (C / ε) *
          hMinusOneNorm
            (fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w (∇ w) φ Dφ) := by
  obtain ⟨A, C₂, hA, hC₂, hcore⟩ := exists_resolvent_gradient_estimate hn hb hb_per hb_div
  have hC : 0 < Real.sqrt (2 * A * C₂ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.sqrt (2 * A * C₂ ^ 2 + 1), hC, ?_⟩
  intro ε hε u hu w hw hw_per hw0
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  set ℓ : (Vec n → ℝ) → (Vec n → Vec n) → ℝ :=
    fun φ Dφ => weakTransport b w φ Dφ - ε * weakDiffusion b w (∇ w) φ Dφ
  by_cases htop : hMinusOneNorm ℓ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos hC hε)).ne']
    exact le_top
  · set S := (hMinusOneNorm ℓ).toReal
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    have hSle : hMinusOneNorm ℓ ≤ ENNReal.ofReal S := (ENNReal.ofReal_toReal htop).ge
    -- The weak functional is homogeneous in the test pair.
    have hhom : ∀ (c : ℝ) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n),
        ℓ (fun x => c * φ x) (fun x => c • Dφ x) = c * ℓ φ Dφ := fun c φ Dφ => by
      show weakTransport b w (fun x => c * φ x) (fun x => c • Dφ x)
          - ε * weakDiffusion b w (∇ w) (fun x => c * φ x) (fun x => c • Dφ x) =
        c * (weakTransport b w φ Dφ - ε * weakDiffusion b w (∇ w) φ Dφ)
      rw [weakTransport_const_mul, weakDiffusion_const_mul]
      ring
    -- `S` bounds the classical pairings with smooth periodic test functions.
    have hbound : ∀ θ : Vec n → ℝ, ContDiff ℝ ∞ θ → IsPeriodic θ →
        |∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume| ≤
          S * Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume) := by
      intro θ hθ hθ_per
      have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
      rw [← weakTransport_sub_mul_weakDiffusion_eq_integral hb hb_per ε hw hw_per hθ1 hθ_per]
      have h := abs_le_mul_toReal_h1Norm_of_hMinusOneNorm_le hhom hS0 hSle
        (isPeriodicH1With_gradient hθ1 hθ_per)
      rwa [h1Norm_eq_ofReal_sqrt_integral (memLp_torus_of_continuous hθ.continuous)
        (memLp_torus_of_continuous (continuous_gradient hθ1)),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
    have key := (hcore ε hε u hu w hw hw_per hw0 S hbound).2.2
    rw [h1Norm_eq_ofReal_sqrt_integral (memLp_torus_of_continuous hw.continuous)
      (memLp_torus_of_continuous (continuous_gradient hw1))]
    calc ENNReal.ofReal (Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume))
        ≤ ENNReal.ofReal (Real.sqrt (2 * A * C₂ ^ 2 + 1) / ε * S) :=
          ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal (Real.sqrt (2 * A * C₂ ^ 2 + 1) / ε) * ENNReal.ofReal S :=
          ENNReal.ofReal_mul (div_pos hC hε).le
      _ = ENNReal.ofReal (Real.sqrt (2 * A * C₂ ^ 2 + 1) / ε) * hMinusOneNorm ℓ := by
          rw [ENNReal.ofReal_toReal htop]

/-- **The resolvent estimate in divergence form (C)** (consumer form of `lem:resolvent` (i) for
`lem:basic-stationary-macro-micro#macro-bounds`, l.2345–2348): for `n ≥ 2` there is `C_R > 0`,
depending only on `n` and `b`, such that for every `ε > 0`, every normalized smooth solution `u`
of `eq:stationary-approx` (the weight premise), every smooth periodic `w` with `∫ w = 0` and
every `C¹` periodic field `D` with `𝓛_ε w = −∇ₓ·D`, `‖w‖_{H¹} ≤ (C_R/ε) ‖D‖_{L²}`. -/
theorem exists_resolvent_estimate_of_eq_neg_divergence (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ (w : Vec n → ℝ) (D : Vec n → Vec n), ContDiff ℝ ∞ w → IsPeriodic w →
        ∫ x, w x ∂torusVolume = 0 → ContDiff ℝ 1 D → IsPeriodic D →
        (∀ x, stationaryCorrectedOperator b ε w x = -divergence D x) →
        Real.sqrt (∫ x, w x ^ 2 ∂torusVolume + ∫ x, ‖∇ w x‖ ^ 2 ∂torusVolume) ≤
          C / ε * Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂torusVolume) := by
  obtain ⟨A, C₂, hA, hC₂, hcore⟩ := exists_resolvent_gradient_estimate hn hb hb_per hb_div
  refine ⟨Real.sqrt (2 * A * C₂ ^ 2 + 1), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro ε hε u hu w D hw hw_per hw0 hD hD_per hLD
  refine (hcore ε hε u hu w hw hw_per hw0 _ fun θ hθ hθ_per => ?_).2.2
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hgθ : Continuous (∇ θ) := continuous_gradient hθ1
  -- `∫ θ 𝓛_ε w = −∫ θ ∇ₓ·D = ∫ D·∇ₓθ`, then Cauchy–Schwarz.
  have e : ∫ x, θ x * stationaryCorrectedOperator b ε w x ∂torusVolume =
      ∫ x, ⟪D x, ∇ θ x⟫ ∂torusVolume := by
    have h := integral_mul_divergence_eq_neg_integral_inner_gradient hθ1 hθ_per hD hD_per
    simp only [hLD, mul_neg, integral_neg]
    linarith
  rw [e]
  have hθ2 : 0 ≤ ∫ x, θ x ^ 2 ∂torusVolume := integral_nonneg fun x => sq_nonneg _
  calc |∫ x, ⟪D x, ∇ θ x⟫ ∂torusVolume|
      ≤ ∫ x, ‖⟪D x, ∇ θ x⟫‖ ∂torusVolume := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖D x‖ * ‖∇ θ x‖ ∂torusVolume :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
          (integrable_torusVolume_of_continuous (hD.continuous.norm.mul hgθ.norm))
          (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
    _ ≤ Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂torusVolume) * Real.sqrt (∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume) :=
        integral_norm_mul_norm_le_sqrt_mul_sqrt hD.continuous hgθ
    _ ≤ Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂torusVolume) *
          Real.sqrt (∫ x, θ x ^ 2 ∂torusVolume + ∫ x, ‖∇ θ x‖ ^ 2 ∂torusVolume) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left hθ2))
          (Real.sqrt_nonneg _)

end StationaryKFP
