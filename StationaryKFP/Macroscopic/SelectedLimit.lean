/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
import StationaryKFP.Macroscopic.LimitUniqueness
import StationaryKFP.Macroscopic.SelectedLimitSteps
import StationaryKFP.Torus.H1Basics
import StationaryKFP.Macroscopic.StationaryExistence
import StationaryKFP.Macroscopic.EnergyIdentity
import StationaryKFP.Torus.WeakIntegrationByParts
import StationaryKFP.Torus.H1Limits
import StationaryKFP.Torus.SobolevBridges
import StationaryKFP.Torus.Bounded
import StationaryKFP.Torus.Basic
import StationaryKFP.Calculus.Coordinates
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Steps 3–6 of Theorem 1.3 and its library form

Graph nodes `thm:selected-stationary-limit#uniqueness`, `#whole-family`,
`#gradient-convergence` and `#uniformity-criterion` (Steps 3–6 of the proof of Theorem 1.3,
`main-ndim-projection.tex` at commit `1f1676f`, l.4020–4105), and the library form of the root
`thm:selected-stationary-limit` (statement l.464–490):
* `IsSelectedLimit.ae_eq_of_ae_le_of_le` (Step 3): a bounded solution of
  `eq:selected-limit-variational` satisfies the hypotheses of `lem:limit-uniqueness` with
  `Λ = max{C, 1/c}`, so every solution equals it in `H¹(𝕋ⁿ)`;
* `exists_isSelectedLimit_ae_bounds`, `IsSelectedLimit.ae_eq` and
  `exists_ae_bounds_of_isSelectedLimit`: a bounded selected limit exists (Steps 1–2 along
  `ε_j = 1/(j + 1)`), any two selected limits agree, and every selected limit is bounded above and
  away from zero;
* `IsSelectedLimit.tendsto_torusL2Norm_sub` (Step 4) and `IsSelectedLimit.tendsto_h1Norm_sub`
  (Step 5): every family of normalized solutions converges to every selected limit, strongly in
  `L²` and weakly in `H¹`, then strongly in `H¹` (`eq:selected-limit-H1`);
* `IsSelectedLimit.ae_eq_one_iff` (Step 6): the criterion `eq:limit-uniformity-criterion`;
* `exists_selected_stationary_limit`: the library form of Theorem 1.3, whose type is the frozen
  statement of `thm_selected_stationary_limit_v1` (`StationaryKFP/Frozen/SelectedStationaryLimit`)
  as a Lean expression. The registered provider `StationaryKFP.Provider.selected_stationary_limit`
  is one application of it.

The solutions `u_{ε_j}` that the source presupposes (l.3958) come from
`exists_isCorrectedStationaryDensity`, in `exists_isSelectedLimit_ae_bounds` only;
the convergence statements hold for every family of normalized solutions (ruling R2), and no
uniqueness of `u_ε` is used. Step 5 takes `u₀ ∈ L^∞` from Step 1 along the given family, as the
source does (l.4065).

The route is the paper's own. Nothing assumes any frozen anchor or provider, an `H⁻¹` duality
argument, the Krein–Rutman theorem, a maximum principle beyond the lemmas of the Kato–Hopf route
(the proof that `u_ε > 0`), elliptic regularity, a mollifier library or outside code. The solution
`u_ε` enters only through `IsCorrectedStationaryDensity b ε u`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-- **Step 3 of Theorem 1.3, uniqueness of the selected profile** (graph node
`thm:selected-stationary-limit#uniqueness`, l.4020–4028): if `w` solves
`eq:selected-limit-variational` and `c ≤ w ≤ C` almost everywhere on the cell with `c > 0` (a
subsequential limit of Steps 1 and 2 is such a `w`, by `#limit-bounds` and `#variational-limit`),
then `Λ = max{C, 1/c} ≥ 1` (which the source leaves implicit), `Λ⁻¹ ≤ w ≤ Λ` almost everywhere,
so `w` satisfies the hypotheses of `lem:limit-uniqueness` (l.4021–4023), and every solution `u`
of `eq:selected-limit-variational` equals `w` in `H¹`: almost everywhere on `ℝⁿ`, with the weak
gradients (l.4024–4027). Route: `IsSelectedLimit.ae_eq_of_ae_bounds` with `w` as the
bounded solution and no bound on `u`. -/
theorem IsSelectedLimit.ae_eq_of_ae_le_of_le {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {w : Vec n → ℝ} {Dw : Vec n → Vec n} (hw : IsSelectedLimit b w Dw)
    {c C : ℝ} (hc : 0 < c) (hwb : ∀ᵐ x ∂torusVolume, c ≤ w x ∧ w x ≤ C) :
    1 ≤ max C c⁻¹ ∧ (∀ᵐ x ∂torusVolume, (max C c⁻¹)⁻¹ ≤ w x ∧ w x ≤ max C c⁻¹) ∧
      ∀ u Du, IsSelectedLimit b u Du → u =ᵐ[volume] w ∧ Du =ᵐ[volume] Dw := by
  have hprob : IsProbabilityMeasure (torusVolume : Measure (Vec n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  -- the mass `∫ w = 1` on a cell of measure one gives `1 ≤ C`
  have hC : 1 ≤ C := by
    have h := integral_mono_ae (hw.1.1.2.2.1.integrable one_le_two) (integrable_const C)
      (hwb.mono fun x hx => hx.2)
    rwa [hw.2.1, integral_const, probReal_univ, one_smul] at h
  have hΛ : 1 ≤ max C c⁻¹ := hC.trans (le_max_left _ _)
  have hcΛ : (max C c⁻¹)⁻¹ ≤ c := by
    calc (max C c⁻¹)⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hc) (le_max_right _ _)
      _ = c := inv_inv c
  have hwΛ : ∀ᵐ x ∂torusVolume, (max C c⁻¹)⁻¹ ≤ w x ∧ w x ≤ max C c⁻¹ :=
    hwb.mono fun x hx => ⟨hcΛ.trans hx.1, hx.2.trans (le_max_left _ _)⟩
  exact ⟨hΛ, hwΛ, fun u Du hu => IsSelectedLimit.ae_eq_of_ae_bounds hb hb_per hu hw hΛ hwΛ⟩

/-- **Steps 1–2 of Theorem 1.3, existence of a bounded selected limit** (the existence half of
"exactly one", the root's edge to `#variational-limit`, l.4016; and the bounds clause, the edge to
`#limit-bounds`, l.3968): there are `0 < c < C`, depending only on `n` and `b`, and a solution
`u₀ ∈ 𝓘_b` of `eq:selected-limit-variational` with `c ≤ u₀ ≤ C` almost everywhere on `ℝⁿ`. Route:
`exists_isCorrectedStationaryDensity` gives the solutions `u_{ε_j}` at `ε_j = 1/(j + 1)` that the
source presupposes at l.3958; then Steps 1–2 (`Macroscopic/SelectedLimitSteps`): `#compactness`,
`#limit-bounds`, `#limit-first-integral` (with the `H¹` bound of `#compactness`) and
`#variational-limit` along the extracted subsequence. -/
theorem exists_isSelectedLimit_ae_bounds (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ u₀ : Vec n → ℝ, ∃ Du₀ : Vec n → Vec n,
      IsSelectedLimit b u₀ Du₀ ∧ ∀ᵐ x, c ≤ u₀ x ∧ u₀ x ≤ C := by
  obtain ⟨c, C, hc, hcC, hbd, hseq⟩ := exists_uniform_bounds_and_strongLimit hn hb hb_per hb_div
  obtain ⟨CG, -, hfi⟩ := exists_isFirstIntegral_of_tendsto_torusL2Norm hb hb_per hb_div
  -- the solutions `u_{ε_j}`, `ε_j = 1/(j + 1)`, from the existence theorem
  have hεpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose v hv using fun j : ℕ => exists_isCorrectedStationaryDensity hb hb_per (hεpos j)
  obtain ⟨φ, hφ, u₀, Du₀, hu₀, hL2, -, hD⟩ := hseq _ hεpos v hv
  have hvφ : ∀ j, IsCorrectedStationaryDensity b (1 / ((φ j : ℝ) + 1)) (v (φ j)) :=
    fun j => hv (φ j)
  have hεφ : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨hae, -, hmass⟩ := ae_bounds_and_integral_eq_one_of_tendsto hvφ
    (fun j x => (hbd _ (hεpos (φ j)) _ (hvφ j)).1 x) hu₀.1 hL2
  have hfi₀ := (hfi (fun j => 1 / ((φ j : ℝ) + 1)) (fun j => v (φ j)) C u₀ Du₀
    (fun j => hεpos (φ j)) hεφ hvφ (fun j => (hbd _ (hεpos (φ j)) _ (hvφ j)).2) hu₀ hL2).2.2.2.2.2
  exact ⟨c, C, hc, hcC, u₀, Du₀,
    isSelectedLimit_of_tendsto hb hb_per hb_div (fun j => hεpos (φ j)) hvφ hfi₀ hmass hL2 hD, hae⟩

/-- **Any two selected limits agree** (consumer form of `#uniqueness`, for the bounds of every
selected limit, the library form of the root and the release): for `n ≥ 2` and a smooth,
periodic, divergence-free `b`, any two solutions of `eq:selected-limit-variational` in `𝓘_b` are
equal in `H¹`: almost everywhere on `ℝⁿ`, with their weak gradients ("exactly one", R3). Route:
the existence target gives a bounded selected limit, and Step 3 applies to each of the two. -/
theorem IsSelectedLimit.ae_eq (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) {u w : Vec n → ℝ}
    {Du Dw : Vec n → Vec n} (hu : IsSelectedLimit b u Du) (hw : IsSelectedLimit b w Dw) :
    u =ᵐ[volume] w ∧ Du =ᵐ[volume] Dw := by
  obtain ⟨c, C, hc, -, u₁, Du₁, h₁, hbd⟩ := exists_isSelectedLimit_ae_bounds hn hb hb_per hb_div
  obtain ⟨-, -, huniq⟩ :=
    IsSelectedLimit.ae_eq_of_ae_le_of_le hb hb_per h₁ hc (ae_restrict_of_ae hbd)
  obtain ⟨hu₁, hDu₁⟩ := huniq u Du hu
  obtain ⟨hw₁, hDw₁⟩ := huniq w Dw hw
  exact ⟨hu₁.trans hw₁.symm, hDu₁.trans hDw₁.symm⟩

/-- **Every selected limit is bounded above and away from zero** (consumer form of the bounds
clause, l.3968 and l.475): there are `0 < c < C`, depending only on `n` and `b`, with
`c ≤ u₀ ≤ C` almost everywhere on `ℝⁿ` for every solution `u₀ ∈ 𝓘_b` of
`eq:selected-limit-variational`. Route: the existence target and the previous target. -/
theorem exists_ae_bounds_of_isSelectedLimit (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ u₀ Du₀, IsSelectedLimit b u₀ Du₀ → ∀ᵐ x, c ≤ u₀ x ∧ u₀ x ≤ C := by
  obtain ⟨c, C, hc, hcC, u₁, Du₁, h₁, hbd⟩ := exists_isSelectedLimit_ae_bounds hn hb hb_per hb_div
  refine ⟨c, C, hc, hcC, fun u₀ Du₀ h₀ => ?_⟩
  filter_upwards [hbd, (IsSelectedLimit.ae_eq hn hb hb_per hb_div h₀ h₁).1] with x hx he
  rw [he]
  exact hx

/-- **Step 4 of Theorem 1.3, convergence of the whole family** (graph node
`thm:selected-stationary-limit#whole-family`, l.4029–4046): for every solution `u₀ ∈ 𝓘_b` of
`eq:selected-limit-variational` and every family `u` of normalized solutions of
`eq:stationary-approx` (ruling R2), `u_ε → u₀` strongly in `L²` and `u_ε ⇀ u₀` weakly in `H¹`
(both components weakly in `L²`) as `ε → 0⁺`. Route: the subsequence principle
`tendsto_nhdsGT_zero_of_subseq_tendsto` (the argument of l.4033–4040); on each sequence
`ε_j → 0⁺`, `#compactness`, `#limit-bounds`, `#limit-first-integral` and `#variational-limit`
("Steps 1 and 2 apply to every sequence", l.4030) give a bounded subsequential limit
`(w₀, Dw₀)`, Step 3 (`IsSelectedLimit.ae_eq_of_ae_le_of_le`, with `w₀` the bounded solution)
gives `u₀ = w₀` and `Du₀ = Dw₀` almost everywhere, and the subsequence converges to `u₀`. -/
theorem IsSelectedLimit.tendsto_torusL2Norm_sub (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (h₀ : IsSelectedLimit b u₀ Du₀)
    {u : ℝ → Vec n → ℝ} (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    Tendsto (fun ε => torusL2Norm (fun x => u ε x - u₀ x)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ g, MemLp g 2 torusVolume → Tendsto (fun ε => ∫ x, u ε x * g x ∂torusVolume)
        (𝓝[>] 0) (𝓝 (∫ x, u₀ x * g x ∂torusVolume))) ∧
      ∀ G, MemLp G 2 torusVolume → Tendsto (fun ε => ∫ x, ⟪∇ (u ε) x, G x⟫ ∂torusVolume)
        (𝓝[>] 0) (𝓝 (∫ x, ⟪Du₀ x, G x⟫ ∂torusVolume)) := by
  obtain ⟨c, C, hc, -, hbd, hseq⟩ := exists_uniform_bounds_and_strongLimit hn hb hb_per hb_div
  obtain ⟨CG, -, hfi⟩ := exists_isFirstIntegral_of_tendsto_torusL2Norm hb hb_per hb_div
  -- Steps 1–3 along a sequence: a subsequence converges to a bounded selected limit `w₀`, which
  -- is `u₀` (Step 3 with `w₀` as the bounded solution)
  have key : ∀ εs : ℕ → ℝ, (∀ j, 0 < εs j) → Tendsto εs atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ,
        Tendsto (fun j => torusL2Norm (fun x => u (εs (φ j)) x - u₀ x)) atTop (𝓝 0) ∧
        (∀ g, MemLp g 2 torusVolume →
          Tendsto (fun j => ∫ x, u (εs (φ j)) x * g x ∂torusVolume) atTop
            (𝓝 (∫ x, u₀ x * g x ∂torusVolume))) ∧
        ∀ G, MemLp G 2 torusVolume →
          Tendsto (fun j => ∫ x, ⟪∇ (u (εs (φ j))) x, G x⟫ ∂torusVolume) atTop
            (𝓝 (∫ x, ⟪Du₀ x, G x⟫ ∂torusVolume)) := by
    intro εs hεs hlim
    have hv : ∀ j, IsCorrectedStationaryDensity b (εs j) (u (εs j)) := fun j => hu _ (hεs j)
    obtain ⟨φ, hφ, w₀, Dw₀, hw₀, hL2, hW, hD⟩ := hseq εs hεs (fun j => u (εs j)) hv
    have hvφ : ∀ j, IsCorrectedStationaryDensity b (εs (φ j)) (u (εs (φ j))) :=
      fun j => hv (φ j)
    have hK : ∀ j, h1Norm (u (εs (φ j))) (∇ (u (εs (φ j)))) ≤ ENNReal.ofReal C :=
      fun j => (hbd _ (hεs (φ j)) _ (hvφ j)).2
    obtain ⟨hae, -, hmass⟩ := ae_bounds_and_integral_eq_one_of_tendsto hvφ
      (fun j x => (hbd _ (hεs (φ j)) _ (hvφ j)).1 x) hw₀.1 hL2
    have hfi₀ := (hfi (fun j => εs (φ j)) (fun j => u (εs (φ j))) C w₀ Dw₀
      (fun j => hεs (φ j)) (hlim.comp hφ.tendsto_atTop) hvφ hK hw₀ hL2).2.2.2.2.2
    have hsel := isSelectedLimit_of_tendsto hb hb_per hb_div (fun j => hεs (φ j)) hvφ hfi₀
      hmass hL2 hD
    obtain ⟨-, -, huniq⟩ :=
      IsSelectedLimit.ae_eq_of_ae_le_of_le hb hb_per hsel hc (ae_restrict_of_ae hae)
    obtain ⟨he, hDe⟩ := huniq u₀ Du₀ h₀
    have he' : u₀ =ᵐ[torusVolume] w₀ := ae_restrict_of_ae he
    have hDe' : Du₀ =ᵐ[torusVolume] Dw₀ := ae_restrict_of_ae hDe
    refine ⟨φ, ?_, fun g hg => ?_, fun G hG => ?_⟩
    · have h : ∀ j, torusL2Norm (fun x => u (εs (φ j)) x - u₀ x) =
          torusL2Norm (fun x => u (εs (φ j)) x - w₀ x) := fun j =>
        eLpNorm_congr_ae (by filter_upwards [he'] with x hx; rw [hx])
      simp only [h]
      exact hL2
    · have h : ∫ x, u₀ x * g x ∂torusVolume = ∫ x, w₀ x * g x ∂torusVolume :=
        integral_congr_ae (by filter_upwards [he'] with x hx; rw [hx])
      rw [h]
      exact hW g hg
    · have h : ∫ x, ⟪Du₀ x, G x⟫ ∂torusVolume = ∫ x, ⟪Dw₀ x, G x⟫ ∂torusVolume :=
        integral_congr_ae (by filter_upwards [hDe'] with x hx; rw [hx])
      rw [h]
      exact hD G hG
  -- the subsequence principle along `ε → 0⁺` (l.4033–4040)
  refine ⟨tendsto_nhdsGT_zero_of_subseq_tendsto fun εs hεs hlim => ?_,
    fun g hg => tendsto_nhdsGT_zero_of_subseq_tendsto fun εs hεs hlim => ?_,
    fun G hG => tendsto_nhdsGT_zero_of_subseq_tendsto fun εs hεs hlim => ?_⟩
  · obtain ⟨φ, h, -, -⟩ := key εs hεs hlim
    exact ⟨φ, h⟩
  · obtain ⟨φ, -, h, -⟩ := key εs hεs hlim
    exact ⟨φ, h g hg⟩
  · obtain ⟨φ, -, -, h⟩ := key εs hεs hlim
    exact ⟨φ, h G hG⟩

/-- **Step 5 of Theorem 1.3, strong convergence of the gradients** (graph node
`thm:selected-stationary-limit#gradient-convergence`, l.4073–4088, Step 5 l.4047–4088): for every
solution `u₀ ∈ 𝓘_b` of `eq:selected-limit-variational` and every family `u` of normalized
solutions: for every `ε > 0`
`|∫ κ_b (u_ε² − u₀²)| ≤ ‖κ_b‖_{L^∞} ‖u_ε − u₀‖_{L²} (‖u_ε‖_{L²} + ‖u₀‖_{L²})`, and the right-hand
side tends to `0` as `ε → 0⁺` (l.4073–4078); so `∫ κ_b (u_ε² − u₀²) → 0` (the right-hand sides of
the two energy identities converge, l.4073); hence `‖∇u_ε‖² → ‖∇u₀‖²` (l.4079–4080); for every
`ε > 0` `‖∇u_ε − ∇u₀‖² = ‖∇u_ε‖² + ‖∇u₀‖² − 2 ∫ ∇u_ε·∇u₀` (l.4083–4087), which tends to `0`; and
`u_ε → u₀` strongly in `H¹(𝕋ⁿ)` (`eq:selected-limit-H1`, l.4088), the frozen convergence
conjunct for every selected limit. Route:
`IsCorrectedStationaryDensity.integral_norm_gradient_sq_eq` (`#energy-identity-eps`),
`IsSelectedLimit.integral_norm_sq_eq` (`#energy-identity-limit`, with `u₀ ∈ L^∞` from Step 1
along the given family: a subsequential limit of `u_{1/(j+1)}` is bounded by `#limit-bounds` and
equals `u₀` by Step 3, l.3968 and l.4065), the previous target (`#whole-family`),
`memLp_top_divergence_acceleration_of_isPeriodic` (`asm:standing-b`), Hölder
(`eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos`, `eLpNorm_smul_le_mul_eLpNorm_of_pos`), the
triangle inequality `‖u_ε‖_{L²} ≤ ‖u_ε − u₀‖_{L²} + ‖u₀‖_{L²}` for the limit of the right-hand
side, the subsequence principle `tendsto_nhdsGT_zero_of_subseq_tendsto` with
`tendsto_integral_mul_mul_of_tendsto_torusL2Norm` for the quadratic term, `norm_sub_sq_real` for
the expansion, and, for the last conjunct, `eLpNorm_two_eq_ofReal_sqrt_integral_sq` and the
definition of `h1Norm`. -/
theorem IsSelectedLimit.tendsto_h1Norm_sub (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n} (h₀ : IsSelectedLimit b u₀ Du₀)
    {u : ℝ → Vec n → ℝ} (hu : ∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) :
    ((∀ ε, 0 < ε → ENNReal.ofReal
        |∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume| ≤
      eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
        torusL2Norm (fun x => u ε x - u₀ x) * (torusL2Norm (u ε) + torusL2Norm u₀)) ∧
      Tendsto (fun ε => eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
          torusL2Norm (fun x => u ε x - u₀ x) * (torusL2Norm (u ε) + torusL2Norm u₀))
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε => ∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => ∫ x, ‖∇ (u ε) x‖ ^ 2 ∂torusVolume) (𝓝[>] 0)
      (𝓝 (∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume)) ∧
    (∀ ε, 0 < ε → ∫ x, ‖∇ (u ε) x - Du₀ x‖ ^ 2 ∂torusVolume =
      ∫ x, ‖∇ (u ε) x‖ ^ 2 ∂torusVolume + ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume -
        2 * ∫ x, ⟪∇ (u ε) x, Du₀ x⟫ ∂torusVolume) ∧
    Tendsto (fun ε => ∫ x, ‖∇ (u ε) x - Du₀ x‖ ^ 2 ∂torusVolume) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x))
      (𝓝[>] 0) (𝓝 0) := by
  have hκ : MemLp (divergence (acceleration b)) ⊤ torusVolume :=
    memLp_top_divergence_acceleration_of_isPeriodic hb hb_per
  have hu₀L2 : MemLp u₀ 2 torusVolume := h₀.1.1.2.2.1
  have hDu₀L2 : MemLp Du₀ 2 torusVolume := h₀.1.1.2.2.2.1
  have huH : ∀ ε, 0 < ε → IsPeriodicH1With (u ε) (∇ (u ε)) := fun ε hε =>
    IsCorrectedStationaryDensity.isPeriodicH1With (hu ε hε)
  obtain ⟨hL2, -, hweakD⟩ := IsSelectedLimit.tendsto_torusL2Norm_sub hn hb hb_per hb_div h₀ hu
  -- `κ_b f²` is integrable for `f ∈ L²`, since `κ_b ∈ L^∞`
  have hint : ∀ f : Vec n → ℝ, MemLp f 2 torusVolume →
      Integrable (fun x => divergence (acceleration b) x * f x * f x) torusVolume :=
    fun f hf => (hκ.fun_mul (r := 2) hf).integrable_mul hf
  have hint2 : ∀ f : Vec n → ℝ, MemLp f 2 torusVolume →
      Integrable (fun x => divergence (acceleration b) x * f x ^ 2) torusVolume :=
    fun f hf => (hint f hf).congr (ae_of_all _ fun x => by ring)
  -- the Hölder bound (l.4073–4078)
  have hbound : ∀ ε, 0 < ε → ENNReal.ofReal
        |∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume| ≤
      eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
        torusL2Norm (fun x => u ε x - u₀ x) * (torusL2Norm (u ε) + torusL2Norm u₀) := by
    intro ε hε
    have hpt : (fun x => divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2)) =
        fun x => divergence (acceleration b) x * ((u ε x - u₀ x) * (u ε x + u₀ x)) := by
      funext x
      ring
    calc ENNReal.ofReal
          |∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume|
        = ‖∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume‖ₑ :=
          (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ x, ‖divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2)‖ₑ ∂torusVolume :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm (fun x => divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2)) 1
            torusVolume := lintegral_enorm_le_eLpNorm_one
      _ ≤ eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
            eLpNorm (fun x => (u ε x - u₀ x) * (u ε x + u₀ x)) 1 torusVolume := by
          rw [hpt]
          exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := divergence (acceleration b))
            (f := fun x => (u ε x - u₀ x) * (u ε x + u₀ x)) 1 one_pos
      _ ≤ eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
            (torusL2Norm (fun x => u ε x - u₀ x) * torusL2Norm (fun x => u ε x + u₀ x)) := by
          gcongr
          exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2)
            (φ := fun x => u ε x - u₀ x) (f := fun x => u ε x + u₀ x) one_pos
      _ ≤ eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
            (torusL2Norm (fun x => u ε x - u₀ x) * (torusL2Norm (u ε) + torusL2Norm u₀)) := by
          gcongr
          exact eLpNorm_add_le (f := u ε) (g := u₀) one_le_two
      _ = eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
            torusL2Norm (fun x => u ε x - u₀ x) * (torusL2Norm (u ε) + torusL2Norm u₀) :=
          (mul_assoc _ _ _).symm
  -- the right-hand side of the Hölder bound tends to `0` (l.4078): `‖u_ε − u₀‖_{L²} → 0` and
  -- `‖u_ε‖_{L²} ≤ ‖u_ε − u₀‖_{L²} + ‖u₀‖_{L²}`
  have hRHS : Tendsto (fun ε => eLpNorm (divergence (acceleration b)) ⊤ torusVolume *
      torusL2Norm (fun x => u ε x - u₀ x) * (torusL2Norm (u ε) + torusL2Norm u₀))
      (𝓝[>] 0) (𝓝 0) := by
    have hK : eLpNorm (divergence (acceleration b)) ⊤ torusVolume ≠ ⊤ := hκ.eLpNorm_ne_top
    have ha : torusL2Norm u₀ ≠ ⊤ := hu₀L2.eLpNorm_ne_top
    have h1 := ENNReal.Tendsto.const_mul hL2 (Or.inr hK)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun ε => torusL2Norm (fun x => u ε x - u₀ x) + 2 * torusL2Norm u₀)
        (𝓝[>] 0) (𝓝 (0 + 2 * torusL2Norm u₀)) :=
      hL2.add (tendsto_const_nhds (x := 2 * torusL2Norm u₀))
    have h2top : 0 + 2 * torusL2Norm u₀ ≠ ⊤ := by
      rw [zero_add]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha
    have h3 := ENNReal.Tendsto.mul h1 (Or.inr h2top) h2 (Or.inr ENNReal.zero_ne_top)
    rw [zero_mul] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun ε => ?_)
    have htri : torusL2Norm (u ε) ≤ torusL2Norm (fun x => u ε x - u₀ x) + torusL2Norm u₀ := by
      have e : u ε = (fun x => u ε x - u₀ x) + u₀ := funext fun x => (sub_add_cancel _ _).symm
      calc torusL2Norm (u ε) = eLpNorm ((fun x => u ε x - u₀ x) + u₀) 2 torusVolume :=
            congrArg (fun f => eLpNorm f 2 torusVolume) e
        _ ≤ torusL2Norm (fun x => u ε x - u₀ x) + torusL2Norm u₀ :=
            eLpNorm_add_le (f := fun x => u ε x - u₀ x) (g := u₀) one_le_two
    have hmono : torusL2Norm (u ε) + torusL2Norm u₀ ≤
        torusL2Norm (fun x => u ε x - u₀ x) + 2 * torusL2Norm u₀ := by
      calc torusL2Norm (u ε) + torusL2Norm u₀
          ≤ torusL2Norm (fun x => u ε x - u₀ x) + torusL2Norm u₀ + torusL2Norm u₀ :=
            add_le_add htri le_rfl
        _ = torusL2Norm (fun x => u ε x - u₀ x) + 2 * torusL2Norm u₀ := by ring
    exact mul_le_mul_of_nonneg_left hmono zero_le
  -- the right-hand sides converge (l.4078), along every sequence `ε_j → 0⁺`
  have hI : Tendsto
      (fun ε => ∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsGT_zero_of_subseq_tendsto fun εs hεs hlim => ⟨id, ?_⟩
    have hseq : Tendsto (fun j => torusL2Norm (fun x => u (εs j) x - u₀ x)) atTop (𝓝 0) :=
      hL2.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hεs⟩)
    have h := tendsto_integral_mul_mul_of_tendsto_torusL2Norm (f := fun j => u (εs j))
      (g := fun j => u (εs j)) hκ hu₀L2 hu₀L2 hseq hseq
    have heq : ∀ j, ∫ x, divergence (acceleration b) x * (u (εs j) x ^ 2 - u₀ x ^ 2)
          ∂torusVolume =
        ∫ x, divergence (acceleration b) x * u (εs j) x * u (εs j) x ∂torusVolume -
          ∫ x, divergence (acceleration b) x * u₀ x * u₀ x ∂torusVolume := fun j => by
      rw [← integral_sub (hint _ (huH _ (hεs j)).2.2.1) (hint _ hu₀L2)]
      congr 1
      funext x
      ring
    have h' := h.sub_const (∫ x, divergence (acceleration b) x * u₀ x * u₀ x ∂torusVolume)
    rw [sub_self] at h'
    simpa only [id, heq] using h'
  -- the energy identities at `ε` and at the limit (`#energy-identity-limit`)
  -- `u₀ ∈ L^∞` (l.4065) from Step 1 along the given family, as in the source: a subsequential
  -- limit `w₀` of `u_{1/(j+1)}` has `c ≤ w₀ ≤ C` (`#limit-bounds`) and is `u₀` (Step 3)
  obtain ⟨c, C, hc, hcC, hbd, hseq⟩ := exists_uniform_bounds_and_strongLimit hn hb hb_per hb_div
  obtain ⟨CG, -, hfi⟩ := exists_isFirstIntegral_of_tendsto_torusL2Norm hb hb_per hb_div
  have hεpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hv : ∀ j : ℕ,
      IsCorrectedStationaryDensity b (1 / ((j : ℝ) + 1)) (u (1 / ((j : ℝ) + 1))) :=
    fun j => hu _ (hεpos j)
  obtain ⟨φ, hφ, w₀, Dw₀, hw₀, hL2w, -, hDw⟩ := hseq _ hεpos _ hv
  have hvφ := fun j => hv (φ j)
  obtain ⟨hae, -, hmass⟩ := ae_bounds_and_integral_eq_one_of_tendsto hvφ
    (fun j x => (hbd _ (hεpos (φ j)) _ (hvφ j)).1 x) hw₀.1 hL2w
  have hfi₀ := (hfi (fun j => 1 / ((φ j : ℝ) + 1)) (fun j => u (1 / ((φ j : ℝ) + 1))) C w₀ Dw₀
    (fun j => hεpos (φ j))
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop) hvφ
    (fun j => (hbd _ (hεpos (φ j)) _ (hvφ j)).2) hw₀ hL2w).2.2.2.2.2
  have hsel := isSelectedLimit_of_tendsto hb hb_per hb_div (fun j => hεpos (φ j)) hvφ hfi₀
    hmass hL2w hDw
  have he := ((IsSelectedLimit.ae_eq_of_ae_le_of_le hb hb_per hsel hc
    (ae_restrict_of_ae hae)).2.2 u₀ Du₀ h₀).1
  have hM : ∀ᵐ x ∂torusVolume, |u₀ x| ≤ C := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae he] with x hx hx'
    rw [hx']
    exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨-, hE₀, hE₀'⟩ := IsSelectedLimit.integral_norm_sq_eq hb hb_per h₀ hM
  have hE : ∀ ε, 0 < ε → ∫ x, ‖∇ (u ε) x‖ ^ 2 ∂torusVolume =
      ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume + (1 / 2) *
        ∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume := by
    intro ε hε
    obtain ⟨hEε, hEε'⟩ :=
      IsCorrectedStationaryDensity.integral_norm_gradient_sq_eq hb hb_per hb_div hε.ne' (hu ε hε)
    have hsplit : ∫ x, divergence (acceleration b) x * (u ε x ^ 2 - u₀ x ^ 2) ∂torusVolume =
        ∫ x, divergence (acceleration b) x * u ε x ^ 2 ∂torusVolume -
          ∫ x, divergence (acceleration b) x * u₀ x ^ 2 ∂torusVolume := by
      rw [← integral_sub (hint2 _ (huH ε hε).2.2.1) (hint2 _ hu₀L2)]
      congr 1
      funext x
      ring
    rw [hsplit, hEε.trans hEε', hE₀.trans hE₀']
    ring
  have hgrad : Tendsto (fun ε => ∫ x, ‖∇ (u ε) x‖ ^ 2 ∂torusVolume) (𝓝[>] 0)
      (𝓝 (∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume)) := by
    have h := (hI.const_mul (1 / 2)).const_add (∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hE ε hε).symm
  -- the expansion of the square (l.4083–4087)
  have hexp : ∀ ε, 0 < ε → ∫ x, ‖∇ (u ε) x - Du₀ x‖ ^ 2 ∂torusVolume =
      ∫ x, ‖∇ (u ε) x‖ ^ 2 ∂torusVolume + ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume -
        2 * ∫ x, ⟪∇ (u ε) x, Du₀ x⟫ ∂torusVolume := by
    intro ε hε
    have hDuL2 : MemLp (∇ (u ε)) 2 torusVolume := (huH ε hε).2.2.2.1
    have i1 : Integrable (fun x => ‖∇ (u ε) x‖ ^ 2) torusVolume :=
      (memLp_two_iff_integrable_sq_norm hDuL2.aestronglyMeasurable).1 hDuL2
    have i2 : Integrable (fun x => ‖Du₀ x‖ ^ 2) torusVolume :=
      (memLp_two_iff_integrable_sq_norm hDu₀L2.aestronglyMeasurable).1 hDu₀L2
    have i3 : Integrable (fun x => ⟪∇ (u ε) x, Du₀ x⟫) torusVolume :=
      integrable_inner_of_memLp_two hDuL2 hDu₀L2
    have hpt : (fun x => ‖∇ (u ε) x - Du₀ x‖ ^ 2) =
        fun x => (‖∇ (u ε) x‖ ^ 2 + ‖Du₀ x‖ ^ 2) - 2 * ⟪∇ (u ε) x, Du₀ x⟫ := by
      funext x
      rw [norm_sub_sq_real]
      ring
    have i12 : Integrable (fun x => ‖∇ (u ε) x‖ ^ 2 + ‖Du₀ x‖ ^ 2) torusVolume := i1.add i2
    rw [hpt, integral_sub i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul]
  have hcross : Tendsto (fun ε => ∫ x, ⟪∇ (u ε) x, Du₀ x⟫ ∂torusVolume) (𝓝[>] 0)
      (𝓝 (∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume)) := by
    have h := hweakD Du₀ hDu₀L2
    have e : ∫ x, ⟪Du₀ x, Du₀ x⟫ ∂torusVolume = ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume := by
      congr 1
      funext x
      exact real_inner_self_eq_norm_sq _
    rwa [e] at h
  have h5 : Tendsto (fun ε => ∫ x, ‖∇ (u ε) x - Du₀ x‖ ^ 2 ∂torusVolume) (𝓝[>] 0) (𝓝 0) := by
    have h := (hgrad.add (tendsto_const_nhds (x := ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume))).sub
      (hcross.const_mul 2)
    rw [show ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume + ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume -
      2 * ∫ x, ‖Du₀ x‖ ^ 2 ∂torusVolume = 0 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hexp ε hε).symm
  -- with the `L²` convergence, the convergence in `H¹` (`eq:selected-limit-H1`, l.4088)
  have hgradL2 : Tendsto (fun ε => torusL2Norm (fun x => ∇ (u ε) x - Du₀ x)) (𝓝[>] 0)
      (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto _).comp h5)
    rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hF : MemLp (fun x => ∇ (u ε) x - Du₀ x) 2 torusVolume :=
      (huH ε hε).2.2.2.1.sub hDu₀L2
    show ENNReal.ofReal (Real.sqrt (∫ x, ‖∇ (u ε) x - Du₀ x‖ ^ 2 ∂torusVolume)) =
      eLpNorm (fun x => ∇ (u ε) x - Du₀ x) 2 torusVolume
    rw [← eLpNorm_norm _ hF.aestronglyMeasurable, eLpNorm_two_eq_ofReal_sqrt_integral_sq hF.norm]
  have hlim0 : ((0 : ℝ≥0∞) ^ 2 + 0 ^ 2) ^ (1 / 2 : ℝ) = 0 := by
    rw [zero_pow two_ne_zero, add_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  refine ⟨⟨hbound, hRHS⟩, hI, hgrad, hexp, h5, ?_⟩
  rw [← hlim0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp
    ((((ENNReal.continuous_pow 2).tendsto _).comp hL2).add
      (((ENNReal.continuous_pow 2).tendsto _).comp hgradL2))

/-- **Step 6 of Theorem 1.3, the criterion for a uniform limit** (graph node
`thm:selected-stationary-limit#uniformity-criterion`, l.4090–4105): `1 ∈ 𝓘_b` has mass one
(l.4091); for every `φ ∈ 𝓘_b`, `∫ (∇1 + c)·∇φ = ∫ c·∇φ = −∫ κ_b φ` (l.4092–4097); all these
pairings vanish exactly when `1` solves the normalized variational problem (l.4098–4101); and for
every solution `u₀ ∈ 𝓘_b` of `eq:selected-limit-variational`, `u₀ ≡ 1` almost everywhere if and
only if `∫ φ κ_b = 0` for every `φ ∈ 𝓘_b` (`eq:limit-uniformity-criterion`, l.4098–4104), the
frozen criterion conjunct. Route: `isFirstIntegral_fun_const`, `volume_unitCube`,
`integral_inner_mul_weakGradient` with `ψ = c`; `→` by
`IsPeriodicH1With.grad_ae_eq_of_ae_eq` (`u₀ = 1` gives `∇u₀ = 0`, which the source leaves
implicit at l.4098) and the variational identity; `←` by
`IsSelectedLimit.ae_eq_of_ae_bounds` with `u = u₀`, `w = 1`, `Λ = 1` (l.4102–4103). -/
theorem IsSelectedLimit.ae_eq_one_iff {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {u₀ : Vec n → ℝ} {Du₀ : Vec n → Vec n}
    (h₀ : IsSelectedLimit b u₀ Du₀) :
    (IsFirstIntegral b (fun _ => 1) (fun _ => 0) ∧ ∫ _ : Vec n, (1 : ℝ) ∂torusVolume = 1) ∧
    (∀ φ Dφ, IsFirstIntegral b φ Dφ →
      ∫ x, ⟪(0 : Vec n) + (1 : ℝ) • acceleration b x, Dφ x⟫ ∂torusVolume =
          ∫ x, ⟪acceleration b x, Dφ x⟫ ∂torusVolume ∧
        ∫ x, ⟪acceleration b x, Dφ x⟫ ∂torusVolume =
          -∫ x, φ x * divergence (acceleration b) x ∂torusVolume) ∧
    ((∀ φ Dφ, IsFirstIntegral b φ Dφ →
        ∫ x, φ x * divergence (acceleration b) x ∂torusVolume = 0) ↔
      IsSelectedLimit b (fun _ => 1) (fun _ => 0)) ∧
    ((u₀ =ᵐ[volume] fun _ => 1) ↔
      ∀ φ Dφ, IsFirstIntegral b φ Dφ →
        ∫ x, φ x * divergence (acceleration b) x ∂torusVolume = 0) := by
  have hprob : IsProbabilityMeasure (torusVolume : Measure (Vec n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩
  have h1 : IsFirstIntegral b (fun _ => 1) (fun _ => 0) := isFirstIntegral_fun_const b 1
  have hmass : ∫ _ : Vec n, (1 : ℝ) ∂torusVolume = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  -- integration by parts against the smooth periodic field `c = (D_x b) b`
  have hibp : ∀ φ Dφ, IsFirstIntegral b φ Dφ →
      ∫ x, ⟪acceleration b x, Dφ x⟫ ∂torusVolume =
        -∫ x, φ x * divergence (acceleration b) x ∂torusVolume := fun φ Dφ hφ => by
    rw [integral_inner_mul_weakGradient (contDiff_acceleration hb) hb_per.isPeriodic_acceleration
      hφ.1]
    simp only [mul_comm]
  have hpair : ∀ φ Dφ, IsFirstIntegral b φ Dφ →
      ∫ x, ⟪(0 : Vec n) + (1 : ℝ) • acceleration b x, Dφ x⟫ ∂torusVolume =
        ∫ x, ⟪acceleration b x, Dφ x⟫ ∂torusVolume := fun φ Dφ _ => by
    simp only [zero_add, one_smul]
  have hcrit : (∀ φ Dφ, IsFirstIntegral b φ Dφ →
        ∫ x, φ x * divergence (acceleration b) x ∂torusVolume = 0) ↔
      IsSelectedLimit b (fun _ => 1) (fun _ => 0) := by
    constructor
    · intro h
      refine ⟨h1, hmass, fun φ Dφ hφ => ?_⟩
      rw [hpair φ Dφ hφ, hibp φ Dφ hφ, h φ Dφ hφ, neg_zero]
    · intro h φ Dφ hφ
      have h' := h.2.2 φ Dφ hφ
      rw [hpair φ Dφ hφ, hibp φ Dφ hφ, neg_eq_zero] at h'
      exact h'
  refine ⟨⟨h1, hmass⟩, fun φ Dφ hφ => ⟨hpair φ Dφ hφ, hibp φ Dφ hφ⟩, hcrit, ?_⟩
  constructor
  · -- `u₀ = 1` gives `∇u₀ = 0` (uniqueness of weak gradients), and the variational identity
    intro h φ Dφ hφ
    have hD : Du₀ =ᵐ[volume] fun _ => 0 :=
      IsPeriodicH1With.grad_ae_eq_of_ae_eq h₀.1.1 (isPeriodicH1With_fun_const 1)
        (ae_restrict_of_ae h)
    have h' := h₀.2.2 φ Dφ hφ
    have hcongr : ∫ x, ⟪Du₀ x + u₀ x • acceleration b x, Dφ x⟫ ∂torusVolume =
        ∫ x, ⟪(0 : Vec n) + (1 : ℝ) • acceleration b x, Dφ x⟫ ∂torusVolume := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae hD] with x hx hDx
      rw [hx, hDx]
    rw [hcongr, hpair φ Dφ hφ, hibp φ Dφ hφ, neg_eq_zero] at h'
    exact h'
  · -- `lem:limit-uniqueness` with `u = u₀`, `w = 1`, `Λ = 1`
    intro h
    exact (IsSelectedLimit.ae_eq_of_ae_bounds hb hb_per h₀ (hcrit.1 h) le_rfl
      (ae_of_all _ fun _ => ⟨by rw [inv_one], le_rfl⟩)).1

/-- **Theorem `thm:selected-stationary-limit` (Theorem 1.3), the library form** (graph node
`thm:selected-stationary-limit`, l.464–490, proof l.3942–4105): exactly one `u₀ ∈ 𝓘_b` (up to null
sets, R3) solves the normalized variational problem `eq:selected-limit-variational`; it is
bounded above and away from zero almost everywhere; every family of normalized solutions of
`eq:stationary-approx` (R2) converges to it strongly in `H¹(𝕋ⁿ)` as `ε → 0⁺`; and `u₀ ≡ 1` exactly
when `κ_b = ∇·c` is orthogonal to every first integral. The type is the frozen statement of
`thm_selected_stationary_limit_v1` (`StationaryKFP/Frozen/SelectedStationaryLimit.lean`) as a
Lean expression, with the frozen binders in the frozen order; the registered provider
`StationaryKFP.Provider.selected_stationary_limit` is one application of this theorem. Route:
`exists_isSelectedLimit_ae_bounds` (existence and the bounds), `IsSelectedLimit.ae_eq` (Step 3
with the existence half) for the uniqueness conjunct, `IsSelectedLimit.tendsto_h1Norm_sub`
(Step 5) for the convergence and `IsSelectedLimit.ae_eq_one_iff` (Step 6) for the criterion. -/
theorem exists_selected_stationary_limit (hn : 2 ≤ n) (b : Vec n → Vec n)
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ u₀ : Vec n → ℝ, ∃ Du₀ : Vec n → Vec n, IsSelectedLimit b u₀ Du₀ ∧
      (∀ w Dw, IsSelectedLimit b w Dw → w =ᵐ[volume] u₀) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᵐ x, c ≤ u₀ x ∧ u₀ x ≤ C) ∧
      (∀ u : ℝ → Vec n → ℝ, (∀ ε, 0 < ε → IsCorrectedStationaryDensity b ε (u ε)) →
        Tendsto (fun ε => h1Norm (fun x => u ε x - u₀ x) (fun x => ∇ (u ε) x - Du₀ x))
          (𝓝[>] 0) (𝓝 0)) ∧
      ((u₀ =ᵐ[volume] fun _ => 1) ↔
        ∀ φ Dφ, IsFirstIntegral b φ Dφ →
          ∫ x, φ x * divergence (acceleration b) x ∂torusVolume = 0) := by
  obtain ⟨c, C, hc, -, u₀, Du₀, h₀, hbd⟩ := exists_isSelectedLimit_ae_bounds hn hb hb_per hb_div
  exact ⟨u₀, Du₀, h₀, fun w Dw hw => (IsSelectedLimit.ae_eq hn hb hb_per hb_div hw h₀).1,
    ⟨c, C, hc, hbd⟩,
    fun u hu => (IsSelectedLimit.tendsto_h1Norm_sub hn hb hb_per hb_div h₀ hu).2.2.2.2.2,
    (IsSelectedLimit.ae_eq_one_iff hb hb_per h₀).2.2.2⟩

end StationaryKFP
