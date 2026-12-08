/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Kinetic.FluxDefect
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Approximation.Projection
import StationaryKFP.Approximation.ProjectionSplit
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure
import StationaryKFP.Kinetic.FiberDomination
import StationaryKFP.Kinetic.FluxDefectMoment
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.VelocityPolynomialSM
import StationaryKFP.Torus.Bounded

/-!
# The class `𝒮_M` in `𝓗`

Infrastructure (no graph node): facts on the class `𝒮_M`
of Definition `def:SM` (`main-ndim-projection.tex`, commit `1f1676f`, l.1592–1597), the space
`𝓗 = L²(𝕋ⁿ × ℝⁿ; M(y) dx dy)` (`gaussianPhaseMeasure`, l.1089–1094) and the Maxwellian
projection `Π f(x) = ∫ f(x, y) M(y) dy` (`maxwellianProjection`, l.1082–1088):

- `MemSM.memLp` and `MemSM.integrable`: `𝒮_M ⊂ 𝓗`, and every function of `𝒮_M` is
  `M(y) dx dy`-integrable, since `M(y) dx dy` is a finite measure (the product of `dx` on the
  cell and the probability measure `M(y) dy`);
- `integrable_fiber_mul_maxwellian` and `integrable_fiber_mul_maxwellian_smul`: for `h ∈ 𝒮_M`
  and every `x`, the fibers `y ↦ h(x, y) M(y)` and `y ↦ h(x, y) M(y) y` are integrable, by the
  fiber domination of `𝒮_M` (`MemSM.exists_iteratedFDeriv_le`);
- `MemSM.maxwellianProjection_add`, `MemSM.maxwellianProjection_sub` and
  `maxwellianProjection_const_mul`: `Π` is additive on `𝒮_M` and homogeneous on every function;
- `integral_maxwellianProjection`: Fubini, `∫_{𝕋ⁿ} Π h dx = ∫∫ h M dx dy` for every
  `M(y) dx dy`-integrable `h`;
- `integral_sq_eq_integral_maxwellianProjection_sq_add`: Pythagoras for the split
  `f = Π f + (I − Π) f` in `𝓗` (`sec:approximation#Pi-orthogonal`, l.1106–1117);
- `MemSM.contDiff_fluxDefect` and `IsPeriodicInPosition.isPeriodic_fluxDefect`: the flux defect
  `𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)` of `eq:flux-defect` (l.2117–2125) is smooth for `h ∈ 𝒮_M`
  and a smooth flow, and periodic for `h` periodic in `x` and a periodic flow, for every real `ε`;
- `MemSM.norm_integral_mul_maxwellian_smul_sq`: `|∫ y f(x, y) M(y) dy|² = Σᵢ (Π(yᵢ f)(x))²`
  for `f ∈ 𝒮_M`.

Four of these lemmas are public copies of private helpers, whose private copies stay:
`MemSM.memLp` of the nine private `memLp_of_memSM` (for example in `Approximation/ErrorMass` and
`Kinetic/MicroscopicXRegularity`), the two fiber integrability lemmas of the private helpers of
`Kinetic/MacroEquation`, and Pythagoras of the private helper of `Kinetic/MicroscopicXRegularity`.
The others are new. `MacroBounds`, `WeightedSplitting`, `StationaryIdentities` and `ActualPair`
use them, among others. No lemma here concerns the stationary densities `u_ε` or `ρ_∞^ε`.
-/

public section

open MeasureTheory
open scoped ContDiff Gradient

namespace StationaryKFP

variable {n : ℕ}

/-! ## `𝒮_M ⊂ 𝓗` and integrability -/

/-- **`𝒮_M ⊂ 𝓗`** (infrastructure, no graph node; l.1592–1597): a function of `𝒮_M` belongs to
`𝓗 = L²(M(y) dx dy)`. Public copy of the nine private `memLp_of_memSM`. -/
theorem MemSM.memLp {f : Vec n × Vec n → ℝ} (hf : MemSM f) : MemLp f 2 gaussianPhaseMeasure := by
  have h := hf.2.2 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  exact (memLp_norm_iff hf.1.continuous.aestronglyMeasurable).1 h

/-- **`𝒮_M` functions are `M(y) dx dy`-integrable** (infrastructure, no graph node; `𝒮_M` of
l.1592–1597, `𝓗` of l.1089–1094), since `M(y) dx dy` is a finite measure: the product of `dx` on
the cell, of volume `1`, and the probability measure `M(y) dy`. -/
theorem MemSM.integrable {f : Vec n × Vec n → ℝ} (hf : MemSM f) :
    Integrable f gaussianPhaseMeasure := by
  have h := hf.memLp
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at h ⊢
  exact h.integrable one_le_two

/-- **Fiber integrability** (infrastructure, no graph node): for `h ∈ 𝒮_M` and every `x`, the
fiber `y ↦ h(x, y) M(y)` is integrable, so `Π h(x)` (l.1082–1086) is a convergent integral.
Public copy of the private helper of `Kinetic/MacroEquation`. -/
theorem integrable_fiber_mul_maxwellian {h : Vec n × Vec n → ℝ} (hh : MemSM h) (x : Vec n) :
    Integrable fun y => h (x, y) * maxwellian y := by
  obtain ⟨G, hG, hhG⟩ := hh.exists_iteratedFDeriv_le 0
  refine (hG 0).mono' ((hh.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
    contDiff_maxwellian.continuous).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hM := (maxwellian_pos y).le
  have h0 : |h (x, y)| ≤ G y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hhG x y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right h0 hM

/-- **Fiber integrability of the first moment** (infrastructure, no graph node): for `h ∈ 𝒮_M`
and every `x`, `y ↦ h(x, y) M(y) y` is integrable, as the velocity moment pairings of l.2135–2136
require. Public copy of the private helper of `Kinetic/MacroEquation`. -/
theorem integrable_fiber_mul_maxwellian_smul {h : Vec n × Vec n → ℝ} (hh : MemSM h) (x : Vec n) :
    Integrable fun y => (h (x, y) * maxwellian y) • y := by
  obtain ⟨G, hG, hhG⟩ := hh.exists_iteratedFDeriv_le 0
  refine (hG 1).mono' (((hh.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
    contDiff_maxwellian.continuous).smul continuous_id).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hM := (maxwellian_pos y).le
  have h0 : |h (x, y)| ≤ G y := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hhG x y
  have hG0 : 0 ≤ G y := (abs_nonneg _).trans h0
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, pow_one]
  calc |h (x, y)| * maxwellian y * ‖y‖ ≤ G y * maxwellian y * (1 + ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h0 hM) (le_add_of_nonneg_left zero_le_one)
          (norm_nonneg _) (mul_nonneg hG0 hM)
    _ = (1 + ‖y‖) * G y * maxwellian y := by ring

/-! ## Linearity of `Π`, Fubini and Pythagoras -/

/-- **Linearity of `Π` on `𝒮_M`: sums** (infrastructure, no graph node; `Π` of l.1082–1086):
`Π(f + g) = Π f + Π g` at every `x`. -/
theorem MemSM.maxwellianProjection_add {f g : Vec n × Vec n → ℝ} (hf : MemSM f) (hg : MemSM g)
    (x : Vec n) :
    maxwellianProjection (fun p => f p + g p) x =
      maxwellianProjection f x + maxwellianProjection g x := by
  show ∫ y, (f (x, y) + g (x, y)) * maxwellian y =
    (∫ y, f (x, y) * maxwellian y) + ∫ y, g (x, y) * maxwellian y
  simp_rw [add_mul]
  exact integral_add (integrable_fiber_mul_maxwellian hf x) (integrable_fiber_mul_maxwellian hg x)

/-- **Linearity of `Π` on `𝒮_M`: differences** (infrastructure, no graph node; `Π` of
l.1082–1086): `Π(f − g) = Π f − Π g` at every `x`. -/
theorem MemSM.maxwellianProjection_sub {f g : Vec n × Vec n → ℝ} (hf : MemSM f) (hg : MemSM g)
    (x : Vec n) :
    maxwellianProjection (fun p => f p - g p) x =
      maxwellianProjection f x - maxwellianProjection g x := by
  show ∫ y, (f (x, y) - g (x, y)) * maxwellian y =
    (∫ y, f (x, y) * maxwellian y) - ∫ y, g (x, y) * maxwellian y
  simp_rw [sub_mul]
  exact integral_sub (integrable_fiber_mul_maxwellian hf x) (integrable_fiber_mul_maxwellian hg x)

/-- **Linearity of `Π`: scalar multiples** (infrastructure, no graph node; `Π` of l.1082–1086):
`Π(c f) = c Π f` at every `x`, for every `f`. -/
theorem maxwellianProjection_const_mul (c : ℝ) (f : Vec n × Vec n → ℝ) (x : Vec n) :
    maxwellianProjection (fun p => c * f p) x = c * maxwellianProjection f x := by
  show ∫ y, c * f (x, y) * maxwellian y = c * ∫ y, f (x, y) * maxwellian y
  simp_rw [mul_assoc]
  exact integral_const_mul c _

/-- **Fubini for `Π`** (infrastructure, no graph node; the mean of `q` in the proof of
`lem:basic-stationary-macro-micro#macro-bounds`): `∫_{𝕋ⁿ} Π h dx = ∫∫ h M dx dy` for every
`M(y) dx dy`-integrable `h`. -/
theorem integral_maxwellianProjection {h : Vec n × Vec n → ℝ}
    (hh : Integrable h gaussianPhaseMeasure) :
    ∫ x, maxwellianProjection h x ∂torusVolume = ∫ p, h p ∂gaussianPhaseMeasure := by
  rw [gaussianPhaseMeasure_eq_torusVolume_prod] at hh ⊢
  rw [integral_prod _ hh]
  simp only [maxwellianProjection_eq_integral_gaussianVelocityMeasure]

/-- **Pythagoras for the split `f = Π f + (I − Π) f`** (infrastructure, no graph node;
`sec:approximation#Pi-orthogonal`, l.1106–1117): `‖f‖²_𝓗 = ‖Π f‖²_{L²} + ‖(I − Π) f‖²_𝓗` for
`f ∈ 𝓗` with `Π f ∈ L²(𝕋ⁿ)`. Public copy of the private helper of
`Kinetic/MicroscopicXRegularity`; `Approximation/WeightedSplitting`, among others, uses it. -/
theorem integral_sq_eq_integral_maxwellianProjection_sq_add {f : Vec n × Vec n → ℝ}
    (hf : MemLp f 2 gaussianPhaseMeasure) (ha : MemLp (maxwellianProjection f) 2 torusVolume) :
    ∫ p, f p ^ 2 ∂gaussianPhaseMeasure =
      ∫ x, maxwellianProjection f x ^ 2 ∂torusVolume
        + ∫ p, (f p - maxwellianProjection f p.1) ^ 2 ∂gaussianPhaseMeasure := by
  have hq : MemLp (fun p => maxwellianProjection f p.1) 2 gaussianPhaseMeasure :=
    memLp_maxwellianProjection hf
  have hr : MemLp (fun p => f p - maxwellianProjection f p.1) 2 gaussianPhaseMeasure :=
    hf.sub hq
  have iq : Integrable (fun p => maxwellianProjection f p.1 ^ 2) gaussianPhaseMeasure :=
    hq.integrable_sq
  have ir : Integrable (fun p => (f p - maxwellianProjection f p.1) ^ 2) gaussianPhaseMeasure :=
    hr.integrable_sq
  have irq : Integrable (fun p => 2 * ((f p - maxwellianProjection f p.1)
      * maxwellianProjection f p.1)) gaussianPhaseMeasure :=
    (hr.integrable_mul hq).const_mul 2
  have iqr : Integrable (fun p => maxwellianProjection f p.1 ^ 2
      + 2 * ((f p - maxwellianProjection f p.1) * maxwellianProjection f p.1))
      gaussianPhaseMeasure :=
    iq.add irq
  have hsplit : (fun p => f p ^ 2) = fun p =>
      maxwellianProjection f p.1 ^ 2
        + 2 * ((f p - maxwellianProjection f p.1) * maxwellianProjection f p.1)
        + (f p - maxwellianProjection f p.1) ^ 2 := by
    funext p
    ring
  rw [hsplit, integral_add iqr ir, integral_add iq irq, integral_const_mul,
    integral_sub_maxwellianProjection_mul hf ha, mul_zero, add_zero,
    integral_fun_fst_gaussianPhaseMeasure fun x => maxwellianProjection f x ^ 2]

/-! ## The flux defect and the first velocity moment -/

/-- **The flux defect of an `𝒮_M` function is smooth** (infrastructure, no graph node): for
`h ∈ 𝒮_M`, `𝒟_ε = ∫ y r M dy + ε (∇ₓq + c q)` of `eq:flux-defect` (l.2117–2125) is smooth, for
every real `ε`. -/
theorem MemSM.contDiff_fluxDefect {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b) (ε : ℝ)
    {h : Vec n × Vec n → ℝ} (hh : MemSM h) : ContDiff ℝ ∞ (fluxDefect b ε h) := by
  have hr : MemSM (fun p => h p - maxwellianProjection h p.1) := hh.sub_maxwellianProjection_fst
  have hmom : ContDiff ℝ ∞
      (fun x => ∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y) := by
    rw [contDiff_euclidean]
    intro i
    have e : (fun x => (∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y) i) =
        maxwellianProjection (fun p => p.2 i * (h p - maxwellianProjection h p.1)) := by
      funext x
      rw [integral_mul_maxwellian_smul_apply (φ := fun y => h (x, y) - maxwellianProjection h x)
        (fun j => integrable_coord_mul_fiber hr j x) i]
      rfl
    rw [e]
    exact (hr.coord_mul i).contDiff_maxwellianProjection
  have hq := hh.contDiff_maxwellianProjection
  exact hmom.add (((contDiff_gradient hq).add (hq.smul (contDiff_acceleration hb))).const_smul ε)

/-- **The flux defect of a function periodic in `x` is periodic** (infrastructure, no graph
node): for `h` periodic in `x`, `𝒟_ε` of `eq:flux-defect` (l.2117–2125) is periodic, in a periodic
flow, for every real `ε`. -/
theorem IsPeriodicInPosition.isPeriodic_fluxDefect {b : Vec n → Vec n} (hb_per : IsPeriodic b)
    (ε : ℝ) {h : Vec n × Vec n → ℝ} (hh : IsPeriodicInPosition h) :
    IsPeriodic (fluxDefect b ε h) := by
  have hq : IsPeriodic (maxwellianProjection h) := hh.isPeriodic_maxwellianProjection
  intro z x
  show (∫ y, ((h (x + latticeVec z, y) - maxwellianProjection h (x + latticeVec z))
        * maxwellian y) • y)
      + ε • (∇ (maxwellianProjection h) (x + latticeVec z)
        + maxwellianProjection h (x + latticeVec z) • acceleration b (x + latticeVec z)) =
    (∫ y, ((h (x, y) - maxwellianProjection h x) * maxwellian y) • y)
      + ε • (∇ (maxwellianProjection h) x + maxwellianProjection h x • acceleration b x)
  simp only [hh z x, hq z x, isPeriodic_gradient hq z x, hb_per.isPeriodic_acceleration z x]

/-- **The norm of a first velocity moment** (infrastructure, no graph node): for `f ∈ 𝒮_M` and
every `x`, `|∫ y f(x, y) M(y) dy|² = Σᵢ (Π(yᵢ f)(x))²`. `Approximation/ActualPair` uses it to
pass from the first-moment bound `lem:stationary-residual-first-moment` to `‖∫ y R M dy‖_{L²}`. -/
theorem MemSM.norm_integral_mul_maxwellian_smul_sq {f : Vec n × Vec n → ℝ} (hf : MemSM f)
    (x : Vec n) :
    ‖∫ y, (f (x, y) * maxwellian y) • y‖ ^ 2 =
      ∑ i, maxwellianProjection (fun p => p.2 i * f p) x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_maxwellian_smul_apply (φ := fun y => f (x, y))
    (fun j => integrable_coord_mul_fiber hf j x) i]
  rfl

end StationaryKFP
