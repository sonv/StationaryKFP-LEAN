/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The transport coefficients `𝓑` and `W`

The structure of the transport coefficient `𝓑(x, y) = (D_x b)(b + y)` and the transport weight
`W(x, y) = y·𝓑(x, y)` of `eq:B-W-def` (`main-ndim-projection.tex` at commit `1f1676f`,
l.1120–1124). This is graph node `lem:T-structure#coefficients`: the first sentence of
`lem:T-structure` and the bounds `eq:B-W-bounds` (l.1170–1180), with the proof at l.1226–1227.

* `𝓑` is affine in `y`: `𝓑 = c + (D_x b) y`, where `c = (D_x b) b` is the acceleration. So `W` is a
  polynomial of degree at most two in `y`: `W = y·c + y·(D_x b) y`, as at l.1302.
* `∇_y·𝓑 = tr(D_x b) = ∇_x·b`, which vanishes for an incompressible `b`.
* For a smooth `ℤⁿ`-periodic `b`, `|∂_x^α 𝓑| ≤ C (1 + |y|)` and `|∂_x^α W| ≤ C (1 + |y|)²`. The
  partial derivatives `∂_x^α` of order `k` are controlled by the norm of the `k`-th Fréchet
  derivative in `x`, as in `MemSM`.

The bounds rest on the fact that every derivative of a smooth periodic function is continuous and
periodic, hence bounded: it takes all its values on the compact closed unit cube `[0,1]ⁿ`.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ## Bounded derivatives of smooth periodic functions -/

/-- A continuous `ℤⁿ`-periodic function on `ℝⁿ` is bounded: it takes all its values on the
compact closed unit cube `[0,1]ⁿ`. -/
private theorem exists_norm_le_of_isPeriodic {F : Type*} [NormedAddCommGroup F] {g : Vec n → F}
    (hg : Continuous g) (hper : IsPeriodic g) : ∃ M, ∀ x, ‖g x‖ ≤ M := by
  have hK : IsCompact (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun x => ?_⟩
  rw [← hper (fun i => -⌊x i⌋) x]
  refine hM _ ⟨WithLp.ofLp (x + latticeVec fun i => -⌊x i⌋), mem_univ_pi.2 fun i => ?_,
    WithLp.toLp_ofLp _ _⟩
  have h : WithLp.ofLp (x + latticeVec fun i => -⌊x i⌋) i = Int.fract (x i) := by
    simp [latticeVec, Int.fract, sub_eq_add_neg]
  rw [h]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Every iterated derivative of a smooth `ℤⁿ`-periodic function on `ℝⁿ` is bounded. -/
private theorem exists_norm_iteratedFDeriv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec n → F} (hf : ContDiff ℝ ∞ f) (hper : IsPeriodic f) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have hper' : IsPeriodic (iteratedFDeriv ℝ k f) := fun z x => by
    rw [← iteratedFDeriv_comp_add_right,
      show (fun w => f (w + latticeVec z)) = f from funext (hper z)]
  obtain ⟨M, hM⟩ :=
    exists_norm_le_of_isPeriodic (hf.continuous_iteratedFDeriv (mod_cast le_top)) hper'
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- The derivative of a `ℤⁿ`-periodic function is `ℤⁿ`-periodic. -/
private theorem isPeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec n → F} (hper : IsPeriodic f) : IsPeriodic (fderiv ℝ f) := fun z x => by
  rw [← fderiv_comp_add_right, show (fun w => f (w + latticeVec z)) = f from funext (hper z)]

/-! ## The transport coefficients -/

/-- `𝓑 = c + (D_x b) y`, where `c = (D_x b) b` is the acceleration. -/
private theorem transportCoeff_eq (b : Vec n → Vec n) (p : Vec n × Vec n) :
    transportCoeff b p = acceleration b p.1 + fderiv ℝ b p.1 p.2 :=
  map_add (fderiv ℝ b p.1) (b p.1) p.2

/-- **`𝓑` is affine in `y`** (graph node `lem:T-structure#coefficients`;
`main-ndim-projection.tex` l.1172, with `𝓑` from `eq:B-W-def`, l.1120–1124):
`𝓑(x, y) = A(x) + B(x) y` with `B(x)` linear. Here `A = c = (D_x b) b` is the acceleration and
`B = D_x b`. -/
theorem transportCoeff_affine (b : Vec n → Vec n) :
    ∃ (A : Vec n → Vec n) (B : Vec n → Vec n →L[ℝ] Vec n),
      ∀ p : Vec n × Vec n, transportCoeff b p = A p.1 + B p.1 p.2 :=
  ⟨acceleration b, fderiv ℝ b, transportCoeff_eq b⟩

/-- **`W` is a polynomial of degree at most two in `y`** (graph node
`lem:T-structure#coefficients`; `main-ndim-projection.tex` l.1172–1173, with `W` from
`eq:B-W-def`, l.1120–1124): `W(x, y) = y·A(x) + y·B(x) y` with `B(x)` linear. Here `A = c` is the
acceleration and `B = D_x b`, so this is `W = y·c + y·(D_x b) y` of l.1302. -/
theorem transportWeight_quadratic (b : Vec n → Vec n) :
    ∃ (A : Vec n → Vec n) (B : Vec n → Vec n →L[ℝ] Vec n),
      ∀ p : Vec n × Vec n, transportWeight b p = ⟪p.2, A p.1⟫ + ⟪p.2, B p.1 p.2⟫ :=
  ⟨acceleration b, fderiv ℝ b, fun p => by
    rw [transportWeight, transportCoeff_eq, inner_add_right]⟩

/-- **`𝓑` is divergence free in `y`** (graph node `lem:T-structure#coefficients`;
`main-ndim-projection.tex` l.1173, proof l.1226–1227): `∇_y·𝓑 = tr(D_x b) = ∇_x·b = 0`. -/
theorem divergence_transportCoeff {b : Vec n → Vec n} (hb_div : ∀ x, divergence b x = 0)
    (x y : Vec n) : divergence (fun y' => transportCoeff b (x, y')) y = 0 := by
  have h : HasFDerivAt (fun y' => transportCoeff b (x, y')) (fderiv ℝ b x) y := by
    simp only [transportCoeff_eq]
    exact (fderiv ℝ b x).hasFDerivAt.const_add _
  rw [← hb_div x]
  simp only [divergence, h.fderiv]

/-- The bound `eq:B-W-bounds` for `𝓑`, with a nonnegative constant. -/
private theorem exists_norm_iteratedFDeriv_transportCoeff_le {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x y : Vec n,
      ‖iteratedFDeriv ℝ k (fun x' => transportCoeff b (x', y)) x‖ ≤ C * (1 + ‖y‖) := by
  have hDb : ContDiff ℝ ∞ (fderiv ℝ b) := (contDiff_infty_iff_fderiv.1 hb).2
  have hDb_per : IsPeriodic (fderiv ℝ b) := isPeriodic_fderiv hb_per
  have hc : ContDiff ℝ ∞ (acceleration b) := hDb.clm_apply hb
  have hc_per : IsPeriodic (acceleration b) := fun z x => by
    simp only [acceleration, hDb_per z x, hb_per z x]
  obtain ⟨M₁, hM₁, h₁⟩ := exists_norm_iteratedFDeriv_le hc hc_per k
  obtain ⟨M₂, hM₂, h₂⟩ := exists_norm_iteratedFDeriv_le hDb hDb_per k
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun x y => ?_⟩
  have hk : (k : ℕ∞ω) ≤ ∞ := mod_cast le_top
  have hsplit : (fun x' => transportCoeff b (x', y)) =
      acceleration b + fun x' => fderiv ℝ b x' y :=
    funext fun x' => transportCoeff_eq b (x', y)
  rw [hsplit, iteratedFDeriv_add_apply (hc.contDiffAt.of_le hk)
    ((hDb.clm_apply contDiff_const).contDiffAt.of_le hk)]
  have h₃ := norm_iteratedFDeriv_clm_apply_const (c := y) (x := x) hDb.contDiffAt hk
  calc _ ≤ ‖iteratedFDeriv ℝ k (acceleration b) x‖ +
        ‖iteratedFDeriv ℝ k (fun x' => fderiv ℝ b x' y) x‖ := norm_add_le _ _
    _ ≤ M₁ + ‖y‖ * M₂ :=
        add_le_add (h₁ x) (h₃.trans (mul_le_mul_of_nonneg_left (h₂ x) (norm_nonneg y)))
    _ ≤ (M₁ + M₂) * (1 + ‖y‖) := by nlinarith [norm_nonneg y]

/-- **The bound `eq:B-W-bounds` for `𝓑`** (graph node `lem:T-structure#coefficients`;
`main-ndim-projection.tex` l.1174–1180, proof l.1226–1227): for a smooth `ℤⁿ`-periodic `b`, the
`k`-th derivative of `𝓑` in `x` is bounded by `C_{b,k} (1 + |y|)`. -/
theorem norm_iteratedFDeriv_transportCoeff_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (k : ℕ) :
    ∃ C, ∀ x y : Vec n,
      ‖iteratedFDeriv ℝ k (fun x' => transportCoeff b (x', y)) x‖ ≤ C * (1 + ‖y‖) :=
  (exists_norm_iteratedFDeriv_transportCoeff_le hb hb_per k).imp fun _ => And.right

/-- **The bound `eq:B-W-bounds` for `W`** (graph node `lem:T-structure#coefficients`;
`main-ndim-projection.tex` l.1174–1180, proof l.1226–1227): for a smooth `ℤⁿ`-periodic `b`, the
`k`-th derivative of `W` in `x` is bounded by `C_{b,k} (1 + |y|)²`. -/
theorem norm_iteratedFDeriv_transportWeight_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (k : ℕ) :
    ∃ C, ∀ x y : Vec n,
      ‖iteratedFDeriv ℝ k (fun x' => transportWeight b (x', y)) x‖ ≤ C * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_transportCoeff_le hb hb_per k
  refine ⟨C, fun x y => ?_⟩
  have hT : ContDiff ℝ ∞ (fun x' => transportCoeff b (x', y)) :=
    (contDiff_infty_iff_fderiv.1 hb).2.clm_apply (hb.add contDiff_const)
  have hW : (fun x' => transportWeight b (x', y)) =
      innerSL ℝ y ∘ fun x' => transportCoeff b (x', y) := rfl
  have h := (innerSL ℝ y).norm_iteratedFDeriv_comp_left (x := x) hT.contDiffAt
    (mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  rw [innerSL_apply_norm] at h
  rw [hW]
  calc _ ≤ ‖y‖ * ‖iteratedFDeriv ℝ k (fun x' => transportCoeff b (x', y)) x‖ := h
    _ ≤ ‖y‖ * (C * (1 + ‖y‖)) := mul_le_mul_of_nonneg_left (hC x y) (norm_nonneg y)
    _ ≤ C * (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]

end StationaryKFP
