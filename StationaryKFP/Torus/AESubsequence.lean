/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Torus.Lattice
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Almost everywhere convergent subsequences

Graph node `ext:ae-subsequence` of `main-ndim-projection.tex` (commit `1f1676f`): a sequence that
converges in `L²(𝕋ⁿ)` has a subsequence that converges almost everywhere (F. Riesz). The source
uses this without proof or citation at l.3967, in step 1 of `thm:selected-stationary-limit`
("Passing to a further subsequence, we obtain convergence almost everywhere"), to pass the bounds
`c_b ≤ u_ε ≤ C_b` of l.3955 to the limit `u₀` (l.3968).

* `exists_strictMono_ae_tendsto_of_torusL2Norm` is the node. Convergence in `L²(𝕋ⁿ)` implies
  convergence in measure (`tendstoInMeasure_of_tendsto_eLpNorm`), and a sequence that converges
  in measure has an almost everywhere convergent subsequence
  (`TendstoInMeasure.exists_seq_tendsto_ae`).
* `ae_bounds_of_tendsto_torusL2Norm` is its use-site form at l.3967–3968: pointwise bounds pass
  to an `L²(𝕋ⁿ)` limit. Along the subsequence the bounds pass to the limit almost everywhere on
  the cell; the limit is periodic, so they hold almost everywhere on `ℝⁿ`
  (`ae_of_ae_torusVolume`).

No measurability hypothesis is needed: on the pinned Mathlib, `eLpNorm` of a function that is not
almost everywhere strongly measurable is `∞`, so the hypothesis forces `f j − g` to be measurable
for all large `j`. Under Mathlib's earlier lower-integral convention the statements would be false.
-/

public section

open MeasureTheory Filter Topology

namespace StationaryKFP

variable {n : ℕ}

/-- **An `L²(𝕋ⁿ)`-convergent sequence has an almost everywhere convergent subsequence**
(F. Riesz). Graph node `ext:ae-subsequence` (TeX l.3967). -/
theorem exists_strictMono_ae_tendsto_of_torusL2Norm {f : ℕ → Vec n → ℝ} {g : Vec n → ℝ}
    (h : Tendsto (fun j => torusL2Norm (fun x => f j x - g x)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂torusVolume, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h).exists_seq_tendsto_ae

/-- **Pointwise bounds pass to `L²(𝕋ⁿ)` limits.** If `c ≤ f_j ≤ C` everywhere and `f_j → g` in
`L²(𝕋ⁿ)` with `g` periodic, then `c ≤ g ≤ C` almost everywhere on `ℝⁿ`. The use-site form of
graph node `ext:ae-subsequence` (TeX l.3967–3968: `c_b ≤ u₀ ≤ C_b` almost everywhere). -/
theorem ae_bounds_of_tendsto_torusL2Norm {f : ℕ → Vec n → ℝ} {g : Vec n → ℝ} {c C : ℝ}
    (hf : ∀ j x, c ≤ f j x ∧ f j x ≤ C) (hg : IsPeriodic g)
    (h : Tendsto (fun j => torusL2Norm (fun x => f j x - g x)) atTop (𝓝 0)) :
    ∀ᵐ x, c ≤ g x ∧ g x ≤ C := by
  obtain ⟨ns, -, hae⟩ := exists_strictMono_ae_tendsto_of_torusL2Norm h
  refine ae_of_ae_torusVolume (fun z x => by rw [hg z x]) ?_
  filter_upwards [hae] with x hx
  exact ⟨ge_of_tendsto' hx fun i => (hf _ x).1, le_of_tendsto' hx fun i => (hf _ x).2⟩

end StationaryKFP
