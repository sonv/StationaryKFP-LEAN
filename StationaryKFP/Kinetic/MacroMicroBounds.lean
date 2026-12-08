/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Kinetic.MacroBounds
import StationaryKFP.Kinetic.MicroscopicEnergy
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Kinetic.SymmetricTransport
import StationaryKFP.Kinetic.TransportAbsorption

/-!
# The macroscopic and microscopic error bounds through the flux defect

Step 5 ("Closing the microscopic estimate") of the proof of
`lem:basic-stationary-macro-micro` in `main-ndim-projection.tex` (commit `1f1676f`; graph node
`lem:basic-stationary-macro-micro#micro-closure`, statement l.2308–2317, proof l.2446–2483), and
the lemma `lem:basic-stationary-macro-micro` itself (graph node of that name, l.2295–2318, proof
l.2320–2484). Let `b` be a smooth, `ℤⁿ`-periodic, incompressible flow and let `h, R ∈ 𝒮_M`
satisfy `𝒯h − ε⁻¹Lh = −εR` and `Π R = 0`, and, in the last two results, `∫∫ h M = 0`
(`eq:stationary-pair-hypotheses`, l.2101–2108). With `q = Π h`, `r = (I − Π) h` and the flux
defect `𝒟_ε` of `eq:flux-defect` (l.2117–2125):

* `exists_sqrt_integral_norm_gradient_sub_maxwellianProjection_sq_le` (the first three
  conjuncts of `#micro-closure`): Young's inequality
  `ε |⟨R, r⟩_𝓗| ≤ (4ε)⁻¹ ‖r‖²_𝓗 + C_b ε³ ‖R‖²_𝓗` (l.2446–2453), the bound
  `ε⁻¹ ‖∇_y r‖²_𝓗 ≤ (2ε)⁻¹ ‖∇_y r‖²_𝓗 + C_b ε ‖q‖²_{L²} + C_b ε³ ‖R‖²_𝓗` (l.2454–2465), and, after
  the absorption, `‖∇_y r‖_𝓗 ≤ C_b ε ‖q‖_{L²} + C_b ε² ‖R‖_𝓗` (l.2466–2473). This part uses
  neither the mass condition nor a solution of `eq:stationary-approx`;
* `exists_basic_micro_by_flux` (the last conjunct of `#micro-closure`, `eq:basic-micro-by-flux`,
  l.2308–2317 and l.2474–2483): `‖∇_y r‖_𝓗 + ‖r‖_𝓗 ≤ C_b ‖𝒟_ε‖_{L²} + C_b ε² ‖R‖_𝓗`;
* `exists_basic_stationary_macro_micro` (the lemma): `eq:basic-macro-resolvent`,
  `‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ C_b ε⁻¹ ‖𝒟_ε‖_{L²}` (l.2299–2306), and `eq:basic-micro-by-flux`.

The norms are real integrals over `gaussianPhaseMeasure = M(y) dx dy` and `torusVolume`:
`‖r‖²_𝓗 = ∫ r²`, `‖∇_y r‖²_𝓗 = ∫ |∇_y r|²`, `‖R‖²_𝓗 = ∫ R²`, `‖q‖²_{L²} = ∫ q²`,
`‖∇ₓq‖²_{L²} = ∫ |∇q|²` and `‖𝒟_ε‖²_{L²} = ∫ |𝒟_ε|²`; a squared norm in the steps of
`#micro-closure` is the integral itself, and an unsquared norm is its square root.

**Route.** The microscopic energy identity `eq:basic-microscopic-energy-identity`
(`inv_mul_integral_norm_gradient_sub_sq_add_eq`) and the symmetric transport
identity `eq:T-h-qr-r2` (`integral_transportOperator_mul_self_eq_split`) give
`ε⁻¹ ‖∇_y r‖²_𝓗 = −⟨𝒯h, h⟩_𝓗 − ε ⟨R, r⟩_𝓗`. Insert the absorption bound
`|⟨𝒯h, h⟩_𝓗| ≤ (4ε)⁻¹ ‖∇_y r‖²_𝓗 + C ε ‖q‖²_{L²}` for `0 < ε ≤ ε_b`
(`abs_integral_transportOperator_mul_self_le`, l.2437–2445), Cauchy–Schwarz and
Young's inequality `ε ‖R‖_𝓗 ‖r‖_𝓗 ≤ (4ε)⁻¹ ‖r‖²_𝓗 + ε³ ‖R‖²_𝓗`, and the Gaussian Poincaré bound
`‖r‖_𝓗 ≤ ‖∇_y r‖_𝓗` (`sqrt_integral_sub_maxwellianProjection_sq_le`, from
`eq:gaussian-poincare`); with `(4ε)⁻¹ + (4ε)⁻¹ = (2ε)⁻¹` this is the second conjunct. The
absorption is the algebra `ε⁻¹ − (2ε)⁻¹ = (2ε)⁻¹` (l.2466), and `√(2C) ≤ C` for `C ≥ 2`; the
constant is `C + 2` for the `C` of the absorption bound. The squared macroscopic bound
(D') (`exists_sq_mul_integral_maxwellianProjection_sq_add_le`, graph node
`lem:basic-stationary-macro-micro#macro-bounds`),
`ε² (‖q‖²_{L²} + ‖∇ₓq‖²_{L²}) ≤ C_D ‖𝒟_ε‖²_{L²}`, gives `ε ‖q‖_{L²} ≤ √C_D ‖𝒟_ε‖_{L²}` for
`eq:basic-micro-by-flux`, where the Poincaré bound bounds `‖r‖_𝓗` once more (l.2482), and, with
`√a + √b ≤ √2 √(a + b)`, `eq:basic-macro-resolvent`.

**The weight premise.** `exists_basic_micro_by_flux` and `exists_basic_stationary_macro_micro`
carry the premise `∀ u, IsCorrectedStationaryDensity b ε u → …`, right after
`∀ ε, 0 < ε → ε ≤ ε_b →`, inherited from `#macro-bounds`: the proof of `lem:resolvent`
(i) divides by the normalized smooth solution `u_ε` of `eq:stationary-approx` at the same `ε`
(l.2012–2016). The premise is discharged by the roots' own hypotheses (Theorems 1.1 and 1.2 (a)
quantify over `u`) or by the existence of `u_ε`. The solution enters only as this weight,
inside `#macro-bounds`: its smoothness and periodicity are part of the frozen solution class
`IsCorrectedStationaryDensity` (`Defs`), and its positivity is the proved
`IsCorrectedStationaryDensity.pos`. Nothing here assumes the Krein–Rutman theorem, the strong
maximum principle, elliptic regularity, or the existence or uniqueness of the solution.

**Ranges and constants.** Every constant is chosen before `ε`, `u`, `h` and `R`, and depends only
on `n` and `b` (l.641–643). The range `0 < ε ≤ ε_b` takes the `ε_b` of the absorption bound,
capped at `1`; (D') holds for every `ε > 0`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## Real inequalities -/

/-- **Cauchy–Schwarz** in `L²`: `|∫ u w| ≤ (∫ u²)^{1/2} (∫ w²)^{1/2}` for real `u, w ∈ L²`. -/
private theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u w : α → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    |∫ a, u a * w a ∂μ| ≤ Real.sqrt (∫ a, u a ^ 2 ∂μ) * Real.sqrt (∫ a, w a ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := u) (g := w)
    Real.HolderConjugate.two_two (by simpa using hu) (by simpa using hw)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  calc |∫ a, u a * w a ∂μ| ≤ ∫ a, |u a * w a| ∂μ := abs_integral_le_integral_abs
    _ = ∫ a, |u a| * |w a| ∂μ := by simp only [abs_mul]
    _ ≤ _ := h

/-- **Young's inequality** with the weight `(4ε)⁻¹` (l.2446–2453):
`ε c a ≤ (4ε)⁻¹ a² + ε³ c²` for `ε > 0`. -/
private theorem mul_mul_le_inv_mul_sq_add {ε a c : ℝ} (hε : 0 < ε) :
    ε * (c * a) ≤ (4 * ε)⁻¹ * a ^ 2 + ε ^ 3 * c ^ 2 := by
  have hc : (4 * ε)⁻¹ * (4 * ε) = 1 := inv_mul_cancel₀ (by positivity)
  have key : (4 * ε)⁻¹ * a ^ 2 + ε ^ 3 * c ^ 2 - ε * (c * a) =
      (4 * ε)⁻¹ * (a - 2 * ε ^ 2 * c) ^ 2 := by
    linear_combination (ε * c * a - ε ^ 3 * c ^ 2) * hc
  have : 0 ≤ (4 * ε)⁻¹ * (a - 2 * ε ^ 2 * c) ^ 2 := by positivity
  linarith

/-- The arithmetic of Step 5 (l.2446–2473), with `G = ‖∇_y r‖²_𝓗`, `S = ‖r‖²_𝓗`,
`Q = ‖q‖²_{L²}`, `P = ‖R‖²_𝓗`, `I = ⟨R, r⟩_𝓗` and `T = ⟨𝒯h, h⟩_𝓗 = A + B/2`: Young's
inequality, the insertion into the energy identity `ε⁻¹ G + A + B/2 = −ε I`, and the
absorption, with the constant `C₇ + 2`. -/
private theorem micro_closure_arith {ε C₇ G S Q P I T A B : ℝ} (hε : 0 < ε) (hC₇ : 0 ≤ C₇)
    (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hSG : S ≤ G)
    (hI : |I| ≤ Real.sqrt P * Real.sqrt S) (hT : |T| ≤ (4 * ε)⁻¹ * G + C₇ * ε * Q)
    (hE : ε⁻¹ * G + A + 1 / 2 * B = -ε * I) (hsplit : T = A + 1 / 2 * B) :
    ε * |I| ≤ (4 * ε)⁻¹ * S + (C₇ + 2) * ε ^ 3 * P ∧
      ε⁻¹ * G ≤ (2 * ε)⁻¹ * G + (C₇ + 2) * ε * Q + (C₇ + 2) * ε ^ 3 * P ∧
      Real.sqrt G ≤ (C₇ + 2) * ε * Real.sqrt Q + (C₇ + 2) * ε ^ 2 * Real.sqrt P := by
  -- Cauchy–Schwarz and Young's inequality (l.2446–2453).
  have hY : ε * |I| ≤ (4 * ε)⁻¹ * S + ε ^ 3 * P := by
    have h1 : ε * |I| ≤ ε * (Real.sqrt P * Real.sqrt S) := mul_le_mul_of_nonneg_left hI hε.le
    have h2 := mul_mul_le_inv_mul_sq_add (a := Real.sqrt S) (c := Real.sqrt P) hε
    rw [Real.sq_sqrt hS, Real.sq_sqrt hP] at h2
    linarith
  have hP3 : 0 ≤ (C₇ + 1) * (ε ^ 3 * P) := mul_nonneg (by linarith) (by positivity)
  have hQ1 : 0 ≤ 2 * (ε * Q) := by positivity
  -- The insertion into the energy identity (l.2454–2465).
  have hTn : -T ≤ |T| := neg_le_abs T
  have hIn : -(ε * I) ≤ ε * |I| := by
    calc -(ε * I) ≤ |ε * I| := neg_le_abs _
      _ = ε * |I| := by rw [abs_mul, abs_of_pos hε]
  have hSG' : (4 * ε)⁻¹ * S ≤ (4 * ε)⁻¹ * G := mul_le_mul_of_nonneg_left hSG (by positivity)
  have hsum : (4 * ε)⁻¹ * G + (4 * ε)⁻¹ * G = (2 * ε)⁻¹ * G := by
    rw [← add_mul]
    congr 1
    field_simp
    ring
  have h2 : ε⁻¹ * G ≤ (2 * ε)⁻¹ * G + (C₇ + 2) * ε * Q + (C₇ + 2) * ε ^ 3 * P := by
    linarith
  refine ⟨by linarith, h2, ?_⟩
  -- The absorption (l.2466–2473): `G ≤ 2 C ε² Q + 2 C ε⁴ P ≤ (C ε √Q + C ε² √P)²`.
  set C := C₇ + 2 with hC
  have hC2 : 2 ≤ C := by linarith
  have hGle : G ≤ 2 * C * ε ^ 2 * Q + 2 * C * ε ^ 4 * P := by
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * ε)
    have e1 : 2 * ε * (ε⁻¹ * G) = 2 * G := by
      field_simp
    have e2 : 2 * ε * ((2 * ε)⁻¹ * G + C * ε * Q + C * ε ^ 3 * P) =
        G + 2 * C * ε ^ 2 * Q + 2 * C * ε ^ 4 * P := by
      field_simp
    linarith
  have hCC : 2 * C ≤ C * C := mul_le_mul_of_nonneg_right hC2 (by linarith)
  have hCQ : 2 * C * (ε ^ 2 * Q) ≤ C * C * (ε ^ 2 * Q) :=
    mul_le_mul_of_nonneg_right hCC (by positivity)
  have hCP : 2 * C * (ε ^ 4 * P) ≤ C * C * (ε ^ 4 * P) :=
    mul_le_mul_of_nonneg_right hCC (by positivity)
  have hsq : (C * ε * Real.sqrt Q + C * ε ^ 2 * Real.sqrt P) ^ 2 =
      C * C * (ε ^ 2 * Real.sqrt Q ^ 2) + 2 * (C * C * ε ^ 3) * (Real.sqrt Q * Real.sqrt P)
        + C * C * (ε ^ 4 * Real.sqrt P ^ 2) := by
    ring
  rw [Real.sq_sqrt hQ, Real.sq_sqrt hP] at hsq
  have hx : 0 ≤ 2 * (C * C * ε ^ 3) * (Real.sqrt Q * Real.sqrt P) := by positivity
  rw [Real.sqrt_le_left (by positivity)]
  linarith

/-- The arithmetic of l.2474–2483: (D') gives `ε ‖q‖_{L²} ≤ √C_D ‖𝒟_ε‖_{L²}`, and the Poincaré
bound `‖r‖_𝓗 ≤ ‖∇_y r‖_𝓗` bounds `‖r‖_𝓗`. -/
private theorem micro_by_flux_arith {ε C₁ CD G S Q Q' F P : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁)
    (hCD : 0 ≤ CD) (hQ' : 0 ≤ Q')
    (h3 : Real.sqrt G ≤ C₁ * ε * Real.sqrt Q + C₁ * ε ^ 2 * Real.sqrt P)
    (hD : ε ^ 2 * (Q + Q') ≤ CD * F) (hSG : Real.sqrt S ≤ Real.sqrt G) :
    Real.sqrt G + Real.sqrt S ≤ 2 * C₁ * (Real.sqrt CD + 1) * Real.sqrt F
      + 2 * C₁ * (Real.sqrt CD + 1) * ε ^ 2 * Real.sqrt P := by
  have hq : ε * Real.sqrt Q ≤ Real.sqrt CD * Real.sqrt F := by
    have h1 : ε ^ 2 * Q ≤ CD * F := by
      have : ε ^ 2 * Q ≤ ε ^ 2 * (Q + Q') :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc ε * Real.sqrt Q = Real.sqrt (ε ^ 2 * Q) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
      _ ≤ Real.sqrt (CD * F) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt CD * Real.sqrt F := Real.sqrt_mul hCD F
  have hG := mul_le_mul_of_nonneg_left hq hC₁.le
  have h0 : 0 ≤ C₁ * Real.sqrt F := by positivity
  have h0' : 0 ≤ C₁ * Real.sqrt CD * ε ^ 2 * Real.sqrt P := by positivity
  linarith

/-- The arithmetic of `eq:basic-macro-resolvent` (l.2299–2306) from (D'):
`‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ √(2 C_D) ε⁻¹ ‖𝒟_ε‖_{L²}`, through `√a + √b ≤ √2 √(a + b)`. -/
private theorem macro_arith {ε CD C Q Q' F : ℝ} (hε : 0 < ε) (hCD : 0 ≤ CD) (hQ : 0 ≤ Q)
    (hQ' : 0 ≤ Q') (hF : 0 ≤ F) (hD : ε ^ 2 * (Q + Q') ≤ CD * F)
    (hC : Real.sqrt (2 * CD) ≤ C) :
    Real.sqrt Q + Real.sqrt Q' ≤ C / ε * Real.sqrt F := by
  have hsq : (Real.sqrt Q + Real.sqrt Q') ^ 2 ≤ 2 * (Q + Q') := by
    have e1 : (Real.sqrt Q + Real.sqrt Q') ^ 2 =
        Real.sqrt Q ^ 2 + 2 * (Real.sqrt Q * Real.sqrt Q') + Real.sqrt Q' ^ 2 := by ring
    have e2 : (Real.sqrt Q - Real.sqrt Q') ^ 2 =
        Real.sqrt Q ^ 2 - 2 * (Real.sqrt Q * Real.sqrt Q') + Real.sqrt Q' ^ 2 := by ring
    have h3 : 0 ≤ (Real.sqrt Q - Real.sqrt Q') ^ 2 := sq_nonneg _
    rw [Real.sq_sqrt hQ, Real.sq_sqrt hQ'] at e1 e2
    linarith
  have key : ε * (Real.sqrt Q + Real.sqrt Q') ≤ Real.sqrt (2 * CD) * Real.sqrt F := by
    rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    calc (ε * (Real.sqrt Q + Real.sqrt Q')) ^ 2 = ε ^ 2 * (Real.sqrt Q + Real.sqrt Q') ^ 2 := by
          ring
      _ ≤ ε ^ 2 * (2 * (Q + Q')) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * (ε ^ 2 * (Q + Q')) := by ring
      _ ≤ 2 * (CD * F) := by linarith
      _ = 2 * CD * F := by ring
  have hdiv : Real.sqrt Q + Real.sqrt Q' ≤ Real.sqrt (2 * CD) * Real.sqrt F / ε := by
    rw [le_div_iff₀ hε]
    linarith
  calc Real.sqrt Q + Real.sqrt Q' ≤ Real.sqrt (2 * CD) * Real.sqrt F / ε := hdiv
    _ = Real.sqrt (2 * CD) / ε * Real.sqrt F := by ring
    _ ≤ C / ε * Real.sqrt F :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hε.le) (Real.sqrt_nonneg _)

/-! ## The microscopic closure -/

/-- **Closing the microscopic estimate, before the flux defect** (graph node
`lem:basic-stationary-macro-micro#micro-closure`, its first three conjuncts; Step 5 of the proof of
`lem:basic-stationary-macro-micro`, l.2446–2473, with the absorption bound of l.2437–2445): for a
smooth, `ℤⁿ`-periodic, incompressible `b` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only
on `n` and `b`, such that for `0 < ε ≤ ε_b` and all `h, R ∈ 𝒮_M` with `𝒯h − ε⁻¹Lh = −εR` and
`Π R = 0`, where `q = Π h` and `r = (I − Π) h`: Young's inequality
`ε |⟨R, r⟩_𝓗| ≤ (4ε)⁻¹ ‖r‖²_𝓗 + C_b ε³ ‖R‖²_𝓗` (l.2446–2453);
`ε⁻¹ ‖∇_y r‖²_𝓗 ≤ (2ε)⁻¹ ‖∇_y r‖²_𝓗 + C_b ε ‖q‖²_{L²} + C_b ε³ ‖R‖²_𝓗` (l.2454–2465); and,
absorbing the first term, `‖∇_y r‖_𝓗 ≤ C_b ε ‖q‖_{L²} + C_b ε² ‖R‖_𝓗` (l.2466–2473). This part
uses no solution of `eq:stationary-approx` and no mass condition. -/
theorem exists_sqrt_integral_norm_gradient_sub_maxwellianProjection_sq_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        (∀ x, maxwellianProjection R x = 0) →
        ε * |∫ p, R p * (h p - maxwellianProjection h p.1) ∂gaussianPhaseMeasure| ≤
            (4 * ε)⁻¹ * ∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure
              + C * ε ^ 3 * ∫ p, R p ^ 2 ∂gaussianPhaseMeasure ∧
          ε⁻¹ * ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
              ∂gaussianPhaseMeasure ≤
            (2 * ε)⁻¹ * ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
                ∂gaussianPhaseMeasure
              + C * ε * ∫ x, maxwellianProjection h x ^ 2 ∂torusVolume
              + C * ε ^ 3 * ∫ p, R p ^ 2 ∂gaussianPhaseMeasure ∧
          Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
              ∂gaussianPhaseMeasure) ≤
            C * ε * Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)
              + C * ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨C₇, hC₇, εb₇, hεb₇, hT⟩ := abs_integral_transportOperator_mul_self_le hb hb_per hb_div
  refine ⟨C₇ + 2, min εb₇ 1, by positivity, lt_min hεb₇ one_pos, min_le_right _ _,
    fun ε hε hεb h R hh hR heq hR0 => ?_⟩
  have hG : 0 ≤ ∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
      ∂gaussianPhaseMeasure := integral_nonneg fun _ => sq_nonneg _
  exact micro_closure_arith hε hC₇ (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    ((Real.sqrt_le_sqrt_iff hG).1 (sqrt_integral_sub_maxwellianProjection_sq_le hh))
    (abs_integral_mul_le_sqrt_mul_sqrt hR.memLp hh.sub_maxwellianProjection_fst.memLp)
    (hT ε hε (hεb.trans (min_le_left _ _)) h hh)
    (inv_mul_integral_norm_gradient_sub_sq_add_eq hb hb_per hb_div hh hR heq hR0)
    (integral_transportOperator_mul_self_eq_split hb hb_per hb_div hh)

/-- **The microscopic bound through the flux defect `eq:basic-micro-by-flux`** (graph node
`lem:basic-stationary-macro-micro#micro-closure`, its last conjunct; l.2308–2317, Step 5
l.2474–2483): for `n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`,
such that for `0 < ε ≤ ε_b`, every normalized smooth solution `u` of `eq:stationary-approx` (the
weight premise) and all `h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses` (l.2101–2108),
`‖∇_y r‖_𝓗 + ‖r‖_𝓗 ≤ C_b ‖𝒟_ε‖_{L²} + C_b ε² ‖R‖_𝓗`, where `r = (I − Π) h` and `𝒟_ε` is the flux
defect of `eq:flux-defect`. It combines `‖∇_y r‖_𝓗 ≤ C_b ε ‖q‖_{L²} + C_b ε² ‖R‖_𝓗` with
`eq:basic-macro-resolvent` and the Gaussian Poincaré inequality for `r`. -/
theorem exists_basic_micro_by_flux (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
            ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
          C * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
            + C * ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨C₁, εb, hC₁, hεb, hεb1, hU⟩ :=
    exists_sqrt_integral_norm_gradient_sub_maxwellianProjection_sq_le hb hb_per hb_div
  obtain ⟨CD, hCD, hD⟩ := exists_sq_mul_integral_maxwellianProjection_sq_add_le hn hb hb_per hb_div
  refine ⟨2 * C₁ * (Real.sqrt CD + 1), εb, by positivity, hεb, hεb1,
    fun ε hε hεle u hu h R hh hR heq hmass hR0 => ?_⟩
  exact micro_by_flux_arith hε hC₁ hCD.le (integral_nonneg fun _ => sq_nonneg _)
    (hU ε hε hεle h R hh hR heq hR0).2.2 (hD ε hε u hu h R hh heq hmass hR0)
    (sqrt_integral_sub_maxwellianProjection_sq_le hh)

/-! ## The lemma -/

/-- **Macroscopic and microscopic error bounds through the flux defect** (graph node
`lem:basic-stationary-macro-micro`, l.2295–2318, proof l.2320–2484): for `n ≥ 2` there are
`C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every
normalized smooth solution `u` of `eq:stationary-approx` (the weight premise) and all
`h, R ∈ 𝒮_M` satisfying `eq:stationary-pair-hypotheses` (l.2101–2108), with `q = Π h`,
`r = (I − Π) h` and the flux defect `𝒟_ε`:
`‖q‖_{L²} + ‖∇ₓq‖_{L²} ≤ C_b ε⁻¹ ‖𝒟_ε‖_{L²}` (`eq:basic-macro-resolvent`) and
`‖∇_y r‖_𝓗 + ‖r‖_𝓗 ≤ C_b ‖𝒟_ε‖_{L²} + C_b ε² ‖R‖_𝓗` (`eq:basic-micro-by-flux`). -/
theorem exists_basic_stationary_macro_micro (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb →
      ∀ u : Vec n → ℝ, IsCorrectedStationaryDensity b ε u →
      ∀ h R : Vec n × Vec n → ℝ, MemSM h → MemSM R →
        (∀ p, transportOperator b h p - ε⁻¹ * ornsteinUhlenbeck h p = -ε * R p) →
        ∫ p, h p ∂gaussianPhaseMeasure = 0 → (∀ x, maxwellianProjection R x = 0) →
        Real.sqrt (∫ x, maxwellianProjection h x ^ 2 ∂torusVolume)
            + Real.sqrt (∫ x, ‖∇ (maxwellianProjection h) x‖ ^ 2 ∂torusVolume) ≤
          C / ε * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) ∧
        Real.sqrt (∫ p, ‖∇ (fun y => h (p.1, y) - maxwellianProjection h p.1) p.2‖ ^ 2
            ∂gaussianPhaseMeasure)
          + Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
          C * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume)
            + C * ε ^ 2 * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure) := by
  obtain ⟨C₂, εb, hC₂, hεb, hεb1, hM⟩ := exists_basic_micro_by_flux hn hb hb_per hb_div
  obtain ⟨CD, hCD, hD⟩ := exists_sq_mul_integral_maxwellianProjection_sq_add_le hn hb hb_per hb_div
  refine ⟨Real.sqrt (2 * CD) + C₂, εb, by positivity, hεb, hεb1,
    fun ε hε hεle u hu h R hh hR heq hmass hR0 => ⟨?_, ?_⟩⟩
  · exact macro_arith hε hCD.le (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      (hD ε hε u hu h R hh heq hmass hR0) (le_add_of_nonneg_right hC₂.le)
  · have hm := hM ε hε hεle u hu h R hh hR heq hmass hR0
    have h1 : 0 ≤ Real.sqrt (2 * CD)
        * Real.sqrt (∫ x, ‖fluxDefect b ε h x‖ ^ 2 ∂torusVolume) := by positivity
    have h2 : 0 ≤ Real.sqrt (2 * CD) * ε ^ 2
        * Real.sqrt (∫ p, R p ^ 2 ∂gaussianPhaseMeasure) := by positivity
    linarith

end StationaryKFP
