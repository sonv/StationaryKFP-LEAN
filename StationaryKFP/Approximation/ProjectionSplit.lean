/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import StationaryKFP.Gaussian.Basic
import StationaryKFP.Gaussian.PhaseMeasure

/-!
# The split `h = q + r`: consumer API

`main-ndim-projection.tex` (commit `1f1676f`) splits a function `h` on `𝕋ⁿ × ℝⁿ` as `h = q + r`
with `q = Π h` and `r = (I − Π) h` (`eq:flux-defect`, l.2117–2125), where
`Π f(x) = ∫ f(x, y) M(y) dy` is the Gaussian average in `y` (l.644–647, l.1082–1094). In Lean,
`q` is the function `p ↦ Π h (p.1)` of the position alone and `r` is `p ↦ h p − Π h (p.1)`.
This module proves two facts that the consumers of the split use. It is shared infrastructure,
not a graph node.

* `Π r = 0`, used at l.2435 ("Since `Π r = 0`") and l.2591. The source derives it from the
  idempotence of `Π` (graph node `sec:approximation#Pi-orthogonal`). Here it holds for every `h`,
  with no integrability assumption: if `y ↦ h(x, y) M(y)` is not integrable, then `Π h(x) = 0`
  (the Bochner integral of a non-integrable function is `0`), so `r(x, ·) = h(x, ·)` and
  `Π r(x) = Π h(x) = 0` as well.
* For a function `a` of the position alone, `∫ a(x) M(y) dx dy = ∫_{𝕋ⁿ} a(x) dx`, because
  `M(y) dy` is a probability measure. With `a = q²` this is `‖q‖_𝓗 = ‖q‖_{L²}`, the identity
  the source uses at l.2411–2423.
-/

public section

open MeasureTheory

namespace StationaryKFP

variable {n : ℕ}

/-- **`Π r = 0` for `r = (I − Π) h`** (`main-ndim-projection.tex` l.2435 and l.2591, with `q` and
`r` from `eq:flux-defect`, l.2117–2125): `Π (h − Π h) = 0`, for every `h`. Consumer API of
graph node `sec:approximation#Pi-orthogonal`. -/
theorem maxwellianProjection_sub_maxwellianProjection (h : Vec n × Vec n → ℝ) (x : Vec n) :
    maxwellianProjection (fun p => h p - maxwellianProjection h p.1) x = 0 := by
  change ∫ y, (h (x, y) - maxwellianProjection h x) * maxwellian y = 0
  by_cases hi : Integrable (fun y => h (x, y) * maxwellian y)
  · have hM : Integrable (fun y : Vec n => maxwellian y) :=
      Integrable.of_integral_ne_zero (by rw [integral_maxwellian]; exact one_ne_zero)
    simp_rw [sub_mul]
    rw [integral_sub hi (hM.const_mul _), integral_const_mul, integral_maxwellian, mul_one]
    exact sub_self _
  · have h0 : maxwellianProjection h x = 0 := integral_undef hi
    simp only [h0, sub_zero]
    exact integral_undef hi

/-- **Integrals of functions of the position alone** (`‖q‖_𝓗 = ‖q‖_{L²}`,
`main-ndim-projection.tex` l.2411–2423): `∫ a(x) M(y) dx dy = ∫_{𝕋ⁿ} a(x) dx`, since `M(y) dy` is
a probability measure. -/
theorem integral_fun_fst_gaussianPhaseMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : Vec n → E) :
    ∫ p, a p.1 ∂gaussianPhaseMeasure = ∫ x, a x ∂torusVolume := by
  rw [gaussianPhaseMeasure_eq_torusVolume_prod, integral_fun_fst, probReal_univ, one_smul]

end StationaryKFP
