/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.Sobolev

/-!
# Norms and limits in `H¹(𝕋ⁿ)`

Infrastructure, no graph node (source commit `1f1676f`): the norm inequalities of the `H¹`
norm of l.648–652 and the `L²` limit tools that carry the smooth forms to `H¹` along the
approximants of the density lemma (ruling R6's route "smooth functions first, then one
density lemma"; the source's "by approximation", l.2068–2069). Every limit is along `atTop`
on `ℕ`.

The proofs are Hölder and Minkowski in `ℝ≥0∞`. On this pin `eLpNorm` is `∞` on functions that
are not almost everywhere strongly measurable, so the norm inequalities hold for every function.
The bilinear limits reduce to one private lemma, the convergence of `∫ ⟪F_N, G_N⟫` for `L²`
convergent fields with values in any real inner product space; the weighted and scalar forms and
the weak pairings are instances of it. Nothing uses a mollifier library or outside code.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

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

/-- Hölder's inequality `‖f g‖_{L¹} ≤ ‖f‖_{L²} ‖g‖_{L²}` on the cell, for every two functions. -/
private theorem eLpNorm_one_mul_le (f g : Vec n → ℝ) :
    eLpNorm (fun x => f x * g x) 1 torusVolume ≤
      eLpNorm f 2 torusVolume * eLpNorm g 2 torusVolume := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm_of_pos (μ := torusVolume) (p := 2) (q := 2)
      (f := f) (g := g) (fun s t : ℝ => s * t) 1 continuous_mul
      (.of_forall fun x => by rw [one_mul]; exact nnnorm_mul_le _ _) one_pos

/-- `‖f‖_p ≤ ‖f − f₀‖_p + ‖f₀‖_p`, for every two functions. -/
private theorem eLpNorm_le_eLpNorm_sub_add {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (f f₀ : α → E) :
    eLpNorm f p μ ≤ eLpNorm (fun x => f x - f₀ x) p μ + eLpNorm f₀ p μ := by
  calc eLpNorm f p μ = eLpNorm ((fun x => f x - f₀ x) + f₀) p μ := by
        congr 1
        funext x
        simp
    _ ≤ _ := eLpNorm_add_le hp

/-- Two integrals differ by at most the `L¹` norm of the difference of the integrands. -/
private theorem edist_integral_le {P Q : Vec n → ℝ} (hP : Integrable P torusVolume)
    (hQ : Integrable Q torusVolume) :
    edist (∫ x, P x ∂torusVolume) (∫ x, Q x ∂torusVolume) ≤
      eLpNorm (fun x => P x - Q x) 1 torusVolume := by
  rw [edist_eq_enorm_sub, ← integral_sub hP hQ]
  exact (enorm_integral_le_lintegral_enorm _).trans lintegral_enorm_le_eLpNorm_one

/-- A real sequence converges when its distance to the limit is eventually bounded by a sequence
of `ℝ≥0∞` that tends to `0`. -/
private theorem tendsto_of_edist_le {u : ℕ → ℝ} {l : ℝ} {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ N in atTop, edist (u N) l ≤ e N) :
    Tendsto u atTop (𝓝 l) := by
  rw [tendsto_iff_edist_tendsto_0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) h

/-- Along an `L²` convergent sequence with an `L²` limit, the terms are eventually in `L²`. -/
private theorem eventually_memLp_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Vec n → E} {F₀ : Vec n → E} (hF₀ : MemLp F₀ 2 torusVolume)
    (hF : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, MemLp (F N) 2 torusVolume := by
  filter_upwards [hF.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hN
  have h : MemLp (fun x => F N x - F₀ x) 2 torusVolume := hN
  have e : F N = (fun x => F N x - F₀ x) + F₀ := by
    funext x
    simp
  rw [e]
  exact h.add hF₀

/-- **The core bilinear limit**: `L²` convergence `F_N → F₀`, `G_N → G₀` of fields with values in
a real inner product space gives `∫ ⟪F_N, G_N⟫ → ∫ ⟪F₀, G₀⟫`. -/
private theorem tendsto_integral_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F G : ℕ → Vec n → E} {F₀ G₀ : Vec n → E}
    (hF₀ : MemLp F₀ 2 torusVolume) (hG₀ : MemLp G₀ 2 torusVolume)
    (hF : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0))
    (hG : Tendsto (fun N => torusL2Norm (fun x => G N x - G₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, ⟪F N x, G N x⟫ ∂torusVolume) atTop
      (𝓝 (∫ x, ⟪F₀ x, G₀ x⟫ ∂torusVolume)) := by
  have hint : ∀ {P Q : Vec n → E}, MemLp P 2 torusVolume → MemLp Q 2 torusVolume →
      Integrable (fun x => ⟪P x, Q x⟫) torusVolume := fun hP hQ =>
    memLp_one_iff_integrable.1
      (lt_of_le_of_lt (eLpNorm_one_inner_le _ _) (ENNReal.mul_lt_top hP hQ))
  have hG₀' : eLpNorm G₀ 2 torusVolume ≠ ⊤ := hG₀.eLpNorm_ne_top
  have he : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x) *
      (torusL2Norm (fun x => G N x - G₀ x) + eLpNorm G₀ 2 torusVolume) +
        eLpNorm F₀ 2 torusVolume * torusL2Norm (fun x => G N x - G₀ x)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul hF (Or.inr (by rwa [zero_add]))
      (hG.add (tendsto_const_nhds (x := eLpNorm G₀ 2 torusVolume)))
      (Or.inr ENNReal.zero_ne_top)
    have h2 := ENNReal.Tendsto.const_mul hG (Or.inr hF₀.eLpNorm_ne_top)
    simpa using h1.add h2
  refine tendsto_of_edist_le he ?_
  filter_upwards [eventually_memLp_of_tendsto hF₀ hF, eventually_memLp_of_tendsto hG₀ hG]
    with N hFN hGN
  refine (edist_integral_le (hint hFN hGN) (hint hF₀ hG₀)).trans ?_
  have e : (fun x => ⟪F N x, G N x⟫ - ⟪F₀ x, G₀ x⟫) =
      fun x => ⟪F N x - F₀ x, G N x⟫ + ⟪F₀ x, G N x - G₀ x⟫ := by
    funext x
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [e]
  refine (eLpNorm_add_le (f := fun x => ⟪F N x - F₀ x, G N x⟫)
    (g := fun x => ⟪F₀ x, G N x - G₀ x⟫) le_rfl).trans
    (add_le_add ((eLpNorm_one_inner_le _ _).trans ?_) (eLpNorm_one_inner_le _ _))
  exact mul_le_mul_right (eLpNorm_le_eLpNorm_sub_add one_le_two (G N) G₀) _

/-- A product with an essentially bounded weight: `‖a f‖_{L²} ≤ ‖a‖_{L^∞} ‖f‖_{L²}`. -/
private theorem eLpNorm_mul_le_top_mul (a f : Vec n → ℝ) :
    eLpNorm (fun x => a x * f x) 2 torusVolume ≤
      eLpNorm a ⊤ torusVolume * eLpNorm f 2 torusVolume :=
  eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := a) (f := f) 2 two_pos

/-- A weight in `L^∞` preserves `L²` convergence. -/
private theorem tendsto_torusL2Norm_smul_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : Vec n → ℝ} (ha : MemLp a ⊤ torusVolume) {F : ℕ → Vec n → E}
    {F₀ : Vec n → E}
    (hF : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => torusL2Norm (fun x => a x • F N x - a x • F₀ x)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hF (Or.inr ha.eLpNorm_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun N => ?_
  have e : (fun x => a x • F N x - a x • F₀ x) = a • fun x => F N x - F₀ x := by
    funext x
    simp [smul_sub]
  show eLpNorm (fun x => a x • F N x - a x • F₀ x) 2 torusVolume ≤ _
  rw [e]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 two_pos

/-- An essentially bounded field preserves `L²` convergence of scalar functions. -/
private theorem tendsto_torusL2Norm_smul_field_sub {V : Vec n → Vec n}
    (hV : MemLp V ⊤ torusVolume) {f : ℕ → Vec n → ℝ} {f₀ : Vec n → ℝ}
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => torusL2Norm (fun x => f N x • V x - f₀ x • V x)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const hf (Or.inr hV.eLpNorm_ne_top)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun N => ?_
  have e : (fun x => f N x • V x - f₀ x • V x) = (fun x => f N x - f₀ x) • V := by
    funext x
    simp [sub_smul]
  show eLpNorm (fun x => f N x • V x - f₀ x • V x) 2 torusVolume ≤ _
  rw [e]
  exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos 2 two_pos

/-- A scalar `L²` function times an essentially bounded field is a field in `L²`. -/
private theorem memLp_smul_field {f : Vec n → ℝ} (hf : MemLp f 2 torusVolume)
    {V : Vec n → Vec n} (hV : MemLp V ⊤ torusVolume) :
    MemLp (fun x => f x • V x) 2 torusVolume :=
  lt_of_le_of_lt (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos (φ := f) (f := V) 2 two_pos)
    (ENNReal.mul_lt_top hf hV)

/-! ### Norm inequalities -/

/-- **`‖w‖_{L²} ≤ ‖w‖_{H¹}`** (infrastructure, no graph node), for every pair, with the norm
`‖w‖²_{H¹} = ‖w‖²_{L²} + ‖∇ₓw‖²_{L²}` of l.648–652. A public copy, under a new name, of the
private helper of `Torus/OperatorBounds`; the identical `torusL2Norm_le_h1Norm` lives in
`Approximation/IntroWeightedL2`, which imports `Kinetic` modules, so no `Torus` or `Macroscopic`
module may import it. -/
theorem torusL2Norm_le_h1Norm_left (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm w ≤ h1Norm w Dw := by
  show torusL2Norm w ≤ (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_self_add

/-- **`‖∇ₓw‖_{L²} ≤ ‖w‖_{H¹}`** (infrastructure, no graph node), for every pair. A public copy,
under a new name, of the private `torusL2Norm_grad_le_h1Norm` of `Torus/OperatorBounds`. -/
theorem torusL2Norm_le_h1Norm_right (w : Vec n → ℝ) (Dw : Vec n → Vec n) :
    torusL2Norm Dw ≤ h1Norm w Dw := by
  show torusL2Norm Dw ≤ (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact le_add_self

/-- **The triangle inequality for `h1Norm`** (infrastructure, no graph node), for every two pairs:
Minkowski in `L²` (`eLpNorm_add_le`, with no measurability hypothesis on this pin) and in `ℝ²`
(`ENNReal.Lp_add_le` on a two-point sum, or a direct estimate). -/
theorem h1Norm_add_le (w v : Vec n → ℝ) (Dw Dv : Vec n → Vec n) :
    h1Norm (fun x => w x + v x) (fun x => Dw x + Dv x) ≤ h1Norm w Dw + h1Norm v Dv := by
  have h1 : torusL2Norm (fun x => w x + v x) ≤ torusL2Norm w + torusL2Norm v :=
    eLpNorm_add_le (f := w) (g := v) one_le_two
  have h2 : torusL2Norm (fun x => Dw x + Dv x) ≤ torusL2Norm Dw + torusL2Norm Dv :=
    eLpNorm_add_le (f := Dw) (g := Dv) one_le_two
  have hM := ENNReal.Lp_add_le Finset.univ ![torusL2Norm w, torusL2Norm Dw]
    ![torusL2Norm v, torusL2Norm Dv] (p := 2) one_le_two
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.rpow_two]
    at hM
  show (torusL2Norm (fun x => w x + v x) ^ 2 + torusL2Norm (fun x => Dw x + Dv x) ^ 2) ^
      (1 / 2 : ℝ) ≤ (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ) +
        (torusL2Norm v ^ 2 + torusL2Norm Dv ^ 2) ^ (1 / 2 : ℝ)
  refine le_trans ?_ hM
  gcongr

/-- **Symmetry of the `h1Norm` of a difference** (infrastructure, no graph node), by
`eLpNorm_sub_comm` in both slots. -/
theorem h1Norm_sub_comm (w v : Vec n → ℝ) (Dw Dv : Vec n → Vec n) :
    h1Norm (fun x => w x - v x) (fun x => Dw x - Dv x) =
      h1Norm (fun x => v x - w x) (fun x => Dv x - Dw x) := by
  have h1 : torusL2Norm (fun x => w x - v x) = torusL2Norm (fun x => v x - w x) :=
    eLpNorm_sub_comm w v 2 torusVolume
  have h2 : torusL2Norm (fun x => Dw x - Dv x) = torusL2Norm (fun x => Dv x - Dw x) :=
    eLpNorm_sub_comm Dw Dv 2 torusVolume
  show (torusL2Norm (fun x => w x - v x) ^ 2 + torusL2Norm (fun x => Dw x - Dv x) ^ 2) ^
      (1 / 2 : ℝ) = (torusL2Norm (fun x => v x - w x) ^ 2 +
        torusL2Norm (fun x => Dv x - Dw x) ^ 2) ^ (1 / 2 : ℝ)
  rw [h1, h2]

/-- **`H¹` convergence gives `L²` convergence of both components** (infrastructure, no graph
node), by the two previous bounds and the squeeze theorem in `ℝ≥0∞`. -/
theorem tendsto_torusL2Norm_of_tendsto_h1Norm {f : ℕ → Vec n → ℝ} {F : ℕ → Vec n → Vec n}
    (h : Tendsto (fun N => h1Norm (f N) (F N)) atTop (𝓝 0)) :
    Tendsto (fun N => torusL2Norm (f N)) atTop (𝓝 0) ∧
      Tendsto (fun N => torusL2Norm (F N)) atTop (𝓝 0) :=
  ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun N => torusL2Norm_le_h1Norm_left (f N) (F N),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun N => torusL2Norm_le_h1Norm_right (f N) (F N)⟩

/-- **The `H¹` norm of a pair in `L²` is finite** (infrastructure, no graph node): if `w` and `Dw`
are square integrable on the cell, `h1Norm w Dw < ∞`; in particular for every `H¹` pair. -/
theorem h1Norm_ne_top {w : Vec n → ℝ} {Dw : Vec n → Vec n} (hw : MemLp w 2 torusVolume)
    (hDw : MemLp Dw 2 torusVolume) : h1Norm w Dw ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top hw.eLpNorm_ne_top,
      ENNReal.pow_ne_top hDw.eLpNorm_ne_top⟩)

/-! ### Limits -/

/-- **Continuity of `eLpNorm`** (infrastructure, no graph node): for `1 ≤ p`,
`‖f_N − f₀‖_p → 0` implies `‖f_N‖_p → ‖f₀‖_p` in `ℝ≥0∞`. Route:
`‖f₀‖ − ‖f_N − f₀‖ ≤ ‖f_N‖ ≤ ‖f_N − f₀‖ + ‖f₀‖` (`eLpNorm_add_le`, `eLpNorm_sub_comm`; no
measurability hypothesis on this pin), and both bounds tend to `‖f₀‖`, also when `‖f₀‖ = ∞`
(`ENNReal.Tendsto.sub`), so no case split is needed. The hypothesis `1 ≤ p` is that of the triangle
inequality; the statement also holds for `p < 1`, which no consumer needs. It serves the
`torusL2Norm` forms of `Torus/PoincareH1` (also on `L²(E)`) and `Torus/SobolevEmbeddingH1`. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → E}
    {f₀ : α → E}
    (h : Tendsto (fun N => eLpNorm (fun x => f N x - f₀ x) p μ) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm (f N) p μ) atTop (𝓝 (eLpNorm f₀ p μ)) := by
  have hlow : ∀ N, eLpNorm f₀ p μ - eLpNorm (fun x => f N x - f₀ x) p μ ≤ eLpNorm (f N) p μ := by
    intro N
    rw [tsub_le_iff_right]
    calc eLpNorm f₀ p μ ≤ eLpNorm (fun x => f₀ x - f N x) p μ + eLpNorm (f N) p μ :=
          eLpNorm_le_eLpNorm_sub_add hp f₀ (f N)
      _ = eLpNorm (f N) p μ + eLpNorm (fun x => f N x - f₀ x) p μ := by
          rw [add_comm]
          congr 1
          exact eLpNorm_sub_comm f₀ (f N) p μ
  have h1 : Tendsto (fun N => eLpNorm (fun x => f N x - f₀ x) p μ + eLpNorm f₀ p μ) atTop
      (𝓝 (eLpNorm f₀ p μ)) := by
    simpa using h.add (tendsto_const_nhds (x := eLpNorm f₀ p μ))
  have h2 : Tendsto (fun N => eLpNorm f₀ p μ - eLpNorm (fun x => f N x - f₀ x) p μ) atTop
      (𝓝 (eLpNorm f₀ p μ)) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 hlow fun N =>
    eLpNorm_le_eLpNorm_sub_add hp (f N) f₀

/-- **Continuity of a weighted mean** (infrastructure, no graph node): for `a ∈ L²(𝕋ⁿ)`, `L²`
convergence `f_N → f₀` gives `∫ a f_N → ∫ a f₀`; with `a = 1` it is the continuity of the mean.
No hypothesis on `f₀` is needed: eventually `a (f_N − f₀)` is integrable, so `a f_N` is
integrable exactly when `a f₀` is, and otherwise both integrals are `0`. Route: Hölder
(`|∫ a (f_N − f₀)| ≤ ‖a‖_{L²} ‖f_N − f₀‖_{L²}`). -/
theorem tendsto_integral_mul_of_tendsto_torusL2Norm {a : Vec n → ℝ}
    (ha : MemLp a 2 torusVolume) {f : ℕ → Vec n → ℝ} {f₀ : Vec n → ℝ}
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, a x * f N x ∂torusVolume) atTop (𝓝 (∫ x, a x * f₀ x ∂torusVolume)) := by
  have hdiff : ∀ᶠ N in atTop, Integrable (fun x => a x * (f N x - f₀ x)) torusVolume := by
    filter_upwards [hf.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hN
    exact memLp_one_iff_integrable.1
      (lt_of_le_of_lt (eLpNorm_one_mul_le _ _) (ENNReal.mul_lt_top ha hN))
  by_cases h0 : Integrable (fun x => a x * f₀ x) torusVolume
  · refine tendsto_of_edist_le (e := fun N => eLpNorm a 2 torusVolume *
      torusL2Norm (fun x => f N x - f₀ x)) ?_ ?_
    · simpa using ENNReal.Tendsto.const_mul hf (Or.inr ha.eLpNorm_ne_top)
    · filter_upwards [hdiff] with N hN
      have hN' : Integrable (fun x => a x * f N x) torusVolume :=
        (hN.add h0).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
      refine (edist_integral_le hN' h0).trans ?_
      have e : (fun x => a x * f N x - a x * f₀ x) = fun x => a x * (f N x - f₀ x) := by
        funext x
        ring
      rw [e]
      exact eLpNorm_one_mul_le _ _
  · have hN : ∀ᶠ N in atTop, ¬ Integrable (fun x => a x * f N x) torusVolume := by
      filter_upwards [hdiff] with N hN hint
      exact h0 ((hint.sub hN).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring))
    rw [integral_undef h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN] with N hN
    exact (integral_undef hN).symm

/-- **Bilinear continuity, scalar form** (infrastructure, no graph node): for an essentially
bounded `a` and `L²` convergence `f_N → f₀`, `g_N → g₀` on the cell,
`∫ a f_N g_N → ∫ a f₀ g₀`. Route: `a f_N g_N − a f₀ g₀ = a (f_N − f₀) g_N + a f₀ (g_N − g₀)` and
Hölder (`‖a‖_{L^∞} ‖f_N − f₀‖_{L²} ‖g_N‖_{L²}`, with `‖g_N‖_{L²}` eventually bounded), or the
continuity of the inner product of `Lp ℝ 2 torusVolume`. -/
theorem tendsto_integral_mul_mul_of_tendsto_torusL2Norm {a : Vec n → ℝ}
    (ha : MemLp a ⊤ torusVolume) {f g : ℕ → Vec n → ℝ} {f₀ g₀ : Vec n → ℝ}
    (hf₀ : MemLp f₀ 2 torusVolume) (hg₀ : MemLp g₀ 2 torusVolume)
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0))
    (hg : Tendsto (fun N => torusL2Norm (fun x => g N x - g₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, a x * f N x * g N x ∂torusVolume) atTop
      (𝓝 (∫ x, a x * f₀ x * g₀ x ∂torusVolume)) := by
  have haf₀ : MemLp (fun x => a x • f₀ x) 2 torusVolume :=
    lt_of_le_of_lt (eLpNorm_mul_le_top_mul a f₀) (ENNReal.mul_lt_top ha hf₀)
  have h := tendsto_integral_inner (E := ℝ) haf₀ hg₀ (tendsto_torusL2Norm_smul_sub ha hf) hg
  have e : ∀ p q : Vec n → ℝ,
      (∫ x, ⟪a x • p x, q x⟫ ∂torusVolume) = ∫ x, a x * p x * q x ∂torusVolume := fun p q => by
    congr 1
    funext x
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  rw [e] at h
  exact h.congr fun N => e (f N) (g N)

/-- **Bilinear continuity, vector form** (infrastructure, no graph node): for an essentially
bounded `a` and `L²` convergence `F_N → F₀`, `G_N → G₀` of vector fields on the cell,
`∫ a ⟪F_N, G_N⟫ → ∫ a ⟪F₀, G₀⟫`. Route as for the scalar form, with
`|⟪u, v⟫| ≤ |u| |v|`. -/
theorem tendsto_integral_mul_inner_of_tendsto_torusL2Norm {a : Vec n → ℝ}
    (ha : MemLp a ⊤ torusVolume) {F G : ℕ → Vec n → Vec n} {F₀ G₀ : Vec n → Vec n}
    (hF₀ : MemLp F₀ 2 torusVolume) (hG₀ : MemLp G₀ 2 torusVolume)
    (hF : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0))
    (hG : Tendsto (fun N => torusL2Norm (fun x => G N x - G₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, a x * ⟪F N x, G N x⟫ ∂torusVolume) atTop
      (𝓝 (∫ x, a x * ⟪F₀ x, G₀ x⟫ ∂torusVolume)) := by
  have haF₀ : MemLp (fun x => a x • F₀ x) 2 torusVolume :=
    lt_of_le_of_lt (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := a) (f := F₀) 2 two_pos)
      (ENNReal.mul_lt_top ha hF₀)
  have h := tendsto_integral_inner (E := Vec n) haF₀ hG₀ (tendsto_torusL2Norm_smul_sub ha hF) hG
  simp only [real_inner_smul_left] at h
  exact h

/-- **Continuity of `∫ f²`** (infrastructure, no graph node): `L²` convergence `f_N → f₀` gives
`∫ f_N² → ∫ f₀²`; the scalar bilinear form with `a = 1`. -/
theorem tendsto_integral_sq_of_tendsto_torusL2Norm {f : ℕ → Vec n → ℝ} {f₀ : Vec n → ℝ}
    (hf₀ : MemLp f₀ 2 torusVolume)
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, f N x ^ 2 ∂torusVolume) atTop (𝓝 (∫ x, f₀ x ^ 2 ∂torusVolume)) := by
  have h := tendsto_integral_inner (E := ℝ) hf₀ hf₀ hf hf
  have e : ∀ p : Vec n → ℝ, (∫ x, ⟪p x, p x⟫ ∂torusVolume) = ∫ x, p x ^ 2 ∂torusVolume :=
    fun p => by
      congr 1
      funext x
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  rw [e] at h
  exact h.congr fun N => e (f N)

/-- **Continuity of `∫ |F|²`** (infrastructure, no graph node): `L²` convergence `F_N → F₀` of
vector fields gives `∫ |F_N|² → ∫ |F₀|²`; the vector bilinear form with `a = 1`. -/
theorem tendsto_integral_norm_sq_of_tendsto_torusL2Norm {F : ℕ → Vec n → Vec n}
    {F₀ : Vec n → Vec n} (hF₀ : MemLp F₀ 2 torusVolume)
    (hF : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, ‖F N x‖ ^ 2 ∂torusVolume) atTop
      (𝓝 (∫ x, ‖F₀ x‖ ^ 2 ∂torusVolume)) := by
  have h := tendsto_integral_inner (E := Vec n) hF₀ hF₀ hF hF
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

/-- **Continuity of the weak transport pairing** (infrastructure, no graph node): for an
essentially bounded field `b` and `L²` convergence of the density `f_N → f₀` and of the test
gradient `G_N → G₀`, `⟨b·∇ₓf_N, φ_N⟩ → ⟨b·∇ₓf₀, φ₀⟩` for the pairing
`weakTransport b f φ G = −∫ f ⟪b, G⟫` of `eq:weak-operators` (l.663–671), which involves the test
function only through its gradient (so `φ_N`, `φ₀` are arbitrary). Route: the vector form with
`a = 1`, `F_N = f_N b` (`eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos`, which needs no
measurability), or Hölder directly. It also serves `∫ f ⟪V, G⟫` for any bounded field `V` (the
flux `J_ε`, the fields of `ext:sobolev-product-rule-H1`). -/
theorem tendsto_weakTransport_of_tendsto_torusL2Norm {b : Vec n → Vec n}
    (hb : MemLp b ⊤ torusVolume) {f : ℕ → Vec n → ℝ} {f₀ : Vec n → ℝ}
    {G : ℕ → Vec n → Vec n} {G₀ : Vec n → Vec n}
    (hf₀ : MemLp f₀ 2 torusVolume) (hG₀ : MemLp G₀ 2 torusVolume)
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0))
    (hG : Tendsto (fun N => torusL2Norm (fun x => G N x - G₀ x)) atTop (𝓝 0))
    (φ : ℕ → Vec n → ℝ) (φ₀ : Vec n → ℝ) :
    Tendsto (fun N => weakTransport b (f N) (φ N) (G N)) atTop
      (𝓝 (weakTransport b f₀ φ₀ G₀)) := by
  have h := (tendsto_integral_inner (E := Vec n) (memLp_smul_field hf₀ hb) hG₀
    (tendsto_torusL2Norm_smul_field_sub hb hf) hG).neg
  simp only [real_inner_smul_left] at h
  exact h

/-- **Continuity of the weak diffusion pairing** (infrastructure, no graph node): for a flow with
essentially bounded acceleration `c = (D_x b) b` and `L²` convergence of the density `f_N → f₀`,
of its gradient `F_N → F₀` and of the test gradient `G_N → G₀`,
`⟨G f_N, φ_N⟩ → ⟨G f₀, φ₀⟩` for `weakDiffusion b f F φ G = −∫ ⟪F + f c, G⟫` of
`eq:weak-operators` (l.663–671). Route: `F_N + f_N c → F₀ + f₀ c` in `L²` (Minkowski and
`eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos`), then the vector form with `a = 1`. -/
theorem tendsto_weakDiffusion_of_tendsto_torusL2Norm {b : Vec n → Vec n}
    (hc : MemLp (acceleration b) ⊤ torusVolume) {f : ℕ → Vec n → ℝ} {f₀ : Vec n → ℝ}
    {F G : ℕ → Vec n → Vec n} {F₀ G₀ : Vec n → Vec n}
    (hf₀ : MemLp f₀ 2 torusVolume) (hF₀ : MemLp F₀ 2 torusVolume)
    (hG₀ : MemLp G₀ 2 torusVolume)
    (hf : Tendsto (fun N => torusL2Norm (fun x => f N x - f₀ x)) atTop (𝓝 0))
    (hF : Tendsto (fun N => torusL2Norm (fun x => F N x - F₀ x)) atTop (𝓝 0))
    (hG : Tendsto (fun N => torusL2Norm (fun x => G N x - G₀ x)) atTop (𝓝 0))
    (φ : ℕ → Vec n → ℝ) (φ₀ : Vec n → ℝ) :
    Tendsto (fun N => weakDiffusion b (f N) (F N) (φ N) (G N)) atTop
      (𝓝 (weakDiffusion b f₀ F₀ φ₀ G₀)) := by
  have hK₀ : MemLp (fun x => F₀ x + f₀ x • acceleration b x) 2 torusVolume :=
    hF₀.add (memLp_smul_field hf₀ hc)
  have hK : Tendsto (fun N => torusL2Norm (fun x => (F N x + f N x • acceleration b x) -
      (F₀ x + f₀ x • acceleration b x))) atTop (𝓝 0) := by
    have h := hF.add (tendsto_torusL2Norm_smul_field_sub hc hf)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun N => ?_
    have e : (fun x => (F N x + f N x • acceleration b x) - (F₀ x + f₀ x • acceleration b x)) =
        (fun x => F N x - F₀ x) + fun x => f N x • acceleration b x - f₀ x • acceleration b x := by
      funext x
      simp only [Pi.add_apply]
      abel
    show eLpNorm _ 2 torusVolume ≤ _
    rw [e]
    exact eLpNorm_add_le one_le_two
  exact (tendsto_integral_inner (E := Vec n) hK₀ hG₀ hK hG).neg

end StationaryKFP
