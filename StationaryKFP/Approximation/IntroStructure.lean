/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.StationaryProfile
public import StationaryKFP.Kinetic.FluxDefect
import StationaryKFP.Approximation.CorrectorTwoSidedBound
import StationaryKFP.Approximation.RefinedError
import StationaryKFP.Approximation.StationaryIdentities
import StationaryKFP.Approximation.StrainNull
import StationaryKFP.Calculus.Coordinates
import StationaryKFP.Kinetic.ProfileSmoothness
import StationaryKFP.Kinetic.ProjectionRegularity
import StationaryKFP.Kinetic.SMBridges
import StationaryKFP.Kinetic.SMClosure
import StationaryKFP.Torus.H1
import StationaryKFP.Torus.L2NormIntegral
import StationaryKFP.Torus.Lattice
import StationaryKFP.Torus.SobolevBridges

/-!
# Theorem 1.2 for a given solution `u`

This module formalizes the proof of `thm:intro-structure` of
`main-ndim-projection.tex` (commit `1f1676f`; statement l.367–396, proof l.3665–3725) for a given
normalized smooth solution `u` of `eq:stationary-approx`, and assembles its three steps into
library forms of the theorem. Here `ρ` is a normalized smooth solution of `eq:stationary-kfp` with
centered profile `φ` and marginal `m` (`marginal`), the error `h = φ − (u + ε g[u])` of the
first-order profile is a variable with its defining equation, `q = Π h`, `r = (I − Π) h`, and
`𝒟_ε` is the flux defect of `h`. The bounds on `q`, `r` and `𝒟_ε` are those of
`prop:refined-error` (`exists_refined_kinetic_error_bounds`).

- `sqrt_integral_sum_sum_strainRate_sq_pos` (infrastructure, no graph node; the edges of
  `thm:intro-structure#lower` to `lem:corrector-coercivity` and `asm:standing-b`, l.3692–3693):
  for a smooth `ℤⁿ`-periodic `b` that is not constant, `‖S‖_{L²} = (∫_{𝕋ⁿ} Σᵢⱼ Sᵢⱼ²)^{1/2} > 0`.
  If the integral vanished, the continuous, nonnegative, periodic integrand would vanish almost
  everywhere on the cell, so almost everywhere on `ℝⁿ` by periodicity (`ae_of_ae_torusVolume`),
  so everywhere by continuity; then `S ≡ 0`, and `b` would be constant by the null case of
  `lem:corrector-coercivity` (`strainRate_eq_zero_iff`, l.1449).
- `exists_intro_structure_projection` (graph node `thm:intro-structure#projection`, Step 1,
  l.3669–3675): `m − u = q` (`stationary_splitting`) and `∫ v ρ dv − (F m − ε ∇ₓm) = 𝒟_ε`
  (`stationary_identities`), so `‖m − u‖_{H¹} = ‖q‖_{H¹} ≤ C_b ε` (`eq:intro-projection`) and the
  `L²` norm of the flux error is at most `C_b ε²` (`eq:intro-flux`), through the bridges
  `h1Norm_eq_ofReal_sqrt_integral` and `torusL2Norm_eq_ofReal_sqrt_integral` for the smooth `q`,
  `∇ₓq` and `𝒟_ε`.
- `exists_intro_structure_micro_upper` (graph node `thm:intro-structure#micro-upper`, Step 2,
  l.3677–3683): `‖ρ − M_b m‖_{L²(M_b⁻¹)} = ‖ε g[u] + r‖_𝓗`
  (`weightedL2Norm_sub_localMaxwellian_mul_marginal`), Minkowski's inequality in
  `𝓗`, the upper half of `eq:corrector-coercivity` (`exists_kineticCorrector_two_sided_bounds`),
  and `‖r‖_𝓗 ≤ C_b ε^{3/2} ≤ C_b ε`, since `ε ≤ 1`.
- `exists_intro_structure_lower` (graph node `thm:intro-structure#lower`, Step 3, l.3685–3724):
  the reverse triangle inequality in `𝓗`, the lower half of `eq:corrector-coercivity`,
  `‖r‖_𝓗 ≤ C ε^{3/2}`, the positivity of `‖S‖_{L²}`, and the choice of `ε_b` with
  `C ε_b^{1/2} ≤ c_b' = (c/(2√2)) ‖S‖_{L²}` (`eq:sharp-constant`, l.3714–3719); then the
  microscopic identity in the frozen norm.
- `exists_projection_structure_upper` and `exists_ofReal_mul_le_weightedL2Norm_sub_marginal`: the
  library forms of part (a) with the upper half of part (b), and of the lower half of part (b),
  for every `ρ` and every `u`.
- `projection_structure_of_exists`: the conclusion of the frozen statement of Theorem 1.2, with
  its binders, under the hypothesis `hex` that `eq:stationary-approx` has a normalized smooth
  solution for every `0 < ε ≤ 1`. The hypothesis is used only for the lower conjunct, which
  quantifies over `ρ` alone. The existence of `u_ε` is this hypothesis and nothing else: it is
  never derived, assumed elsewhere or constructed.

Each constant is chosen before `ε` and depends only on `n` and `b`. The solution `u` enters only
through its hypothesis `hu : IsCorrectedStationaryDensity b ε u`: its smoothness and periodicity
come from the frozen solution class `IsCorrectedStationaryDensity` (`Defs`: `hu.1` and `hu.2.1`).
The proofs here use the positivity of `u` only through `prop:refined-error` and
`eq:corrector-coercivity`, which obtain it from `IsCorrectedStationaryDensity.pos`. No target
carries the weight premise of `exists_stationary_kinetic_stability`: `prop:refined-error` discharges
it with `hu`. Nothing here assumes the Krein–Rutman theorem, the strong maximum principle, elliptic
regularity, or the existence or uniqueness of the solution. The density `ρ` enters through
`hρ : IsKineticStationaryDensity b ε ρ` and `hφ : MemSM (centeredProfile b ρ)`, the explicit premise
of ruling R1, in place of `lem:stationary-kinetic-smoothness`; nothing here assumes the
Hairer–Pavliotis results or the uniqueness of `ρ`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Gradient Laplacian RealInnerProductSpace ContDiff

namespace StationaryKFP

variable {n : ℕ}

/-! ## Private helpers -/

/-- The entries of the strain-rate tensor `S` of a smooth flow are continuous. -/
private theorem continuous_strainRate_entry {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (i j : Fin n) : Continuous fun x => strainRate b x i j := by
  have hJ (i j : Fin n) : Continuous fun x => jacobianEntry b x i j :=
    (PiLp.continuous_apply 2 _ i).comp
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ((hJ i j).add (hJ j i)).div_const 2

/-- The entries of the strain-rate tensor `S` of a `ℤⁿ`-periodic flow are `ℤⁿ`-periodic. -/
private theorem isPeriodic_strainRate_entry {b : Vec n → Vec n} (hb_per : IsPeriodic b)
    (i j : Fin n) : IsPeriodic fun x => strainRate b x i j := fun z x => by
  show (fderiv ℝ b (x + latticeVec z) (EuclideanSpace.single j 1) i
      + fderiv ℝ b (x + latticeVec z) (EuclideanSpace.single i 1) j) / 2 =
    (fderiv ℝ b x (EuclideanSpace.single j 1) i + fderiv ℝ b x (EuclideanSpace.single i 1) j) / 2
  rw [isPeriodic_fderiv hb_per z x]

/-- The error `h = φ − (u + ε g[u])` lies in `𝒮_M`, since `φ ∈ 𝒮_M` (R1) and
`u + ε g[u] ∈ 𝒮_M`. -/
private theorem memSM_of_eq_centeredProfile_sub {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) {ε : ℝ} {ρ : Vec n × Vec n → ℝ} (hφ : MemSM (centeredProfile b ρ))
    {u : Vec n → ℝ} (hu : IsCorrectedStationaryDensity b ε u) {h : Vec n × Vec n → ℝ}
    (hh : h = fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) : MemSM h := by
  rw [hh]
  exact hφ.sub (memSM_firstOrderProfile hb hb_per hu.1 hu.2.1 ε)

/-- The reverse triangle inequality in `L²(μ)`, in real form: for `f, g ∈ L²(μ)` and `t ≥ 0`,
`t ‖f‖ − ‖g‖ ≤ ‖t f + g‖`, where `‖f‖ = (∫ f² dμ)^{1/2}`. -/
private theorem mul_sqrt_integral_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    t * Real.sqrt (∫ x, f x ^ 2 ∂μ) - Real.sqrt (∫ x, g x ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, (t * f x + g x) ^ 2 ∂μ) := by
  have htf : MemLp (fun x => t * f x) 2 μ := hf.const_mul t
  have hF : MemLp (fun x => t * f x + g x) 2 μ := htf.add hg
  -- Minkowski: `‖t f‖ = ‖(t f + g) − g‖ ≤ ‖t f + g‖ + ‖g‖`.
  have hmink : eLpNorm (fun x => t * f x) 2 μ ≤
      eLpNorm (fun x => t * f x + g x) 2 μ + eLpNorm g 2 μ := by
    have heq : (fun x => t * f x) = (fun x => t * f x + g x) - g := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact eLpNorm_sub_le one_le_two
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq htf, eLpNorm_two_eq_ofReal_sqrt_integral_sq hF,
    eLpNorm_two_eq_ofReal_sqrt_integral_sq hg,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    at hmink
  -- `‖t f‖ = t ‖f‖`, since `t ≥ 0`.
  have e : ∫ x, (t * f x) ^ 2 ∂μ = t ^ 2 * ∫ x, f x ^ 2 ∂μ := by
    simp only [mul_pow]
    exact integral_const_mul _ _
  rw [e, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht] at hmink
  linarith

/-! ## The proof of `thm:intro-structure` -/

/-- **The strain rate of a non-constant flow is not zero in `L²`** (infrastructure, no graph node
of its own: the edges of `thm:intro-structure#lower` to `lem:corrector-coercivity` and
`asm:standing-b`, l.3692–3693): for a smooth `ℤⁿ`-periodic `b` that is not constant,
`‖S‖_{L²} = (∫_{𝕋ⁿ} Σᵢⱼ Sᵢⱼ²)^{1/2} > 0`, where `S = ½ (D_x b + (D_x b)^⊤)`. By the null case of
`lem:corrector-coercivity` (`strainRate_eq_zero_iff`, l.1449), `S ≢ 0`, and `S` is continuous and
periodic. -/
theorem sqrt_integral_sum_sum_strainRate_sq_pos {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hnc : ¬ ∃ b₀, ∀ x, b x = b₀) :
    0 < Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume) := by
  set F : Vec n → ℝ := fun x => ∑ i, ∑ j, strainRate b x i j ^ 2 with hF_def
  have hFc : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_strainRate_entry hb i j).pow 2
  have hF0 : 0 ≤ F := fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg _
  have hFper : ∀ (z : Fin n → ℤ) (x : Vec n), F (x + latticeVec z) = F x := fun z x => by
    simp only [hF_def, isPeriodic_strainRate_entry hb_per _ _ z x]
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (integral_nonneg hF0) fun h0 => hnc ?_)
  -- `F = 0` almost everywhere on the cell, so on `ℝⁿ` by periodicity, so everywhere.
  have hae : ∀ᵐ x ∂torusVolume, F x = 0 :=
    (integral_eq_zero_iff_of_nonneg hF0 (integrable_torusVolume_of_continuous hFc)).1 h0.symm
  have hae' : ∀ᵐ x ∂(volume : Measure (Vec n)), F x = 0 :=
    ae_of_ae_torusVolume (fun z x => by rw [hFper z x]) hae
  have hF : F = fun _ => 0 := (Continuous.ae_eq_iff_eq volume hFc continuous_const).1 hae'
  refine (strainRate_eq_zero_iff hb hb_per).1 fun x i j => ?_
  have hx : ∑ i, ∑ j, strainRate b x i j ^ 2 = 0 := congrFun hF x
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (strainRate b x i j)).1 hx i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    sq_nonneg (strainRate b x i j)).1 hi j (Finset.mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 hij

/-- **Part (a): the projection and the flux** (graph node `thm:intro-structure#projection`,
statement l.372–385, Step 1 of the proof, l.3669–3675): for `n ≥ 2` there are `C_b > 0` and
`ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized
smooth solution `ρ` of `eq:stationary-kfp` with centered profile in `𝒮_M` (R1), with marginal `m`,
the normalized smooth solution `u` of `eq:stationary-approx`, and the error `h^ε` with `q = Π h^ε`:
`m − u = q` (`eq:stationary-splitting`), so `‖m − u‖_{H¹} = ‖q‖_{H¹} ≤ C_b ε`
(`eq:intro-projection`); and `∫ v ρ dv − (F m − ε ∇ₓm) = 𝒟_ε` (`eq:stationary-flux-identity`), so
its `L²` norm is at most `C_b ε²` (`eq:intro-flux`). -/
theorem exists_intro_structure_projection (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ h : Vec n × Vec n → ℝ,
      h = (fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) →
        (fun x => marginal ρ x - u x) = maxwellianProjection h ∧
          h1Norm (fun x => marginal ρ x - u x) (∇ fun x => marginal ρ x - u x) =
            h1Norm (maxwellianProjection h) (∇ (maxwellianProjection h)) ∧
          h1Norm (maxwellianProjection h) (∇ (maxwellianProjection h)) ≤
            ENNReal.ofReal (C * ε) ∧
          (fun x => flux ρ x - (marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x)) =
            fluxDefect b ε h ∧
          torusL2Norm (fun x => flux ρ x -
              (marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x)) ≤
            ENNReal.ofReal (C * ε ^ 2) := by
  obtain ⟨C, εb, hC, hεb, hεb1, hR⟩ := exists_refined_kinetic_error_bounds hn hb hb_per hb_div
  refine ⟨C, εb, hC, hεb, hεb1, fun ε hε hεle ρ u hρ hφ hu h hh => ?_⟩
  obtain ⟨hD, hq, -, -⟩ := hR ε hε hεle ρ u hρ hφ hu h hh
  have hhSM : MemSM h := memSM_of_eq_centeredProfile_sub hb hb_per hφ hu hh
  have hqs : ContDiff ℝ ∞ (maxwellianProjection h) := hhSM.contDiff_maxwellianProjection
  -- `m − u = q` (`eq:stationary-splitting`).
  have e1 : (fun x => marginal ρ x - u x) = maxwellianProjection h := funext fun x => by
    have := ((stationary_splitting hb hb_per hφ hu hh).2.2.1 x).2
    linarith
  -- `∫ v ρ dv − (F m − ε ∇ₓm) = 𝒟_ε` (`eq:stationary-flux-identity`).
  have e2 : (fun x => flux ρ x - (marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x)) =
      fluxDefect b ε h := funext fun x => by
    beta_reduce
    rw [(stationary_identities hb hb_per hφ hu hh).2.2.2.1 x]
    abel
  have e3 : h1Norm (maxwellianProjection h) (∇ (maxwellianProjection h)) ≤
      ENNReal.ofReal (C * ε) := by
    rw [h1Norm_eq_ofReal_sqrt_integral (memLp_torus_of_continuous hqs.continuous)
      (memLp_torus_of_continuous (contDiff_gradient hqs).continuous)]
    exact ENNReal.ofReal_le_ofReal hq
  refine ⟨e1, by rw [e1], e3, e2, ?_⟩
  rw [e2, torusL2Norm_eq_ofReal_sqrt_integral (hhSM.contDiff_fluxDefect hb ε).continuous]
  exact ENNReal.ofReal_le_ofReal hD

/-- **Part (b), the upper bound** (graph node `thm:intro-structure#micro-upper`, statement
l.386–389, Step 2 of the proof, l.3677–3683): for `n ≥ 2` there are `C_b > 0` and
`ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`, every normalized
smooth solution `ρ` of `eq:stationary-kfp` with centered profile in `𝒮_M` (R1), with marginal `m`,
the normalized smooth solution `u` of `eq:stationary-approx` and the error `h^ε` with
`r = (I − Π) h^ε`:
`‖ρ − M_b m‖_{L²(M_b⁻¹)} = ‖ε g[u] + r‖_𝓗 ≤ ε ‖g[u]‖_𝓗 + ‖r‖_𝓗 ≤ C_b ε`, using
`eq:corrector-coercivity` (upper half) and `‖r‖_𝓗 ≤ C_b ε^{3/2}`. -/
theorem exists_intro_structure_micro_upper (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C εb : ℝ, 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ h : Vec n × Vec n → ℝ,
      h = (fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) →
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) =
            eLpNorm (fun p => ε * kineticCorrector b u (∇ u) p
              + (h p - maxwellianProjection h p.1)) 2 gaussianPhaseMeasure ∧
          eLpNorm (fun p => ε * kineticCorrector b u (∇ u) p
              + (h p - maxwellianProjection h p.1)) 2 gaussianPhaseMeasure ≤
            ENNReal.ofReal ε * eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure
              + eLpNorm (fun p => h p - maxwellianProjection h p.1) 2 gaussianPhaseMeasure ∧
          ENNReal.ofReal ε * eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure
              + eLpNorm (fun p => h p - maxwellianProjection h p.1) 2 gaussianPhaseMeasure ≤
            ENNReal.ofReal (C * ε) := by
  obtain ⟨C₁, εb, hC₁, hεb, hεb1, hR⟩ := exists_refined_kinetic_error_bounds hn hb hb_per hb_div
  obtain ⟨_c, Cg, -, hcor⟩ := exists_kineticCorrector_two_sided_bounds hn hb hb_per hb_div
  refine ⟨max Cg 0 + C₁, εb, add_pos_of_nonneg_of_pos (le_max_right _ _) hC₁, hεb, hεb1,
    fun ε hε hεle ρ u hρ hφ hu h hh => ⟨?_, ?_, ?_⟩⟩
  · -- The microscopic identity (`thm:intro-structure#micro-identity`).
    obtain ⟨-, h2, h3⟩ := weightedL2Norm_sub_localMaxwellian_mul_marginal hb hb_per hρ hφ hu hh
    exact h2.trans h3
  · -- Minkowski in `𝓗`, and `‖ε g[u]‖_𝓗 = ε ‖g[u]‖_𝓗`.
    have e : eLpNorm (fun p => ε * kineticCorrector b u (∇ u) p) 2 gaussianPhaseMeasure =
        ENNReal.ofReal ε * eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure := by
      rw [← Real.enorm_of_nonneg hε.le]
      exact eLpNorm_const_smul ε (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure
    rw [← e]
    exact eLpNorm_add_le (f := fun p => ε * kineticCorrector b u (∇ u) p)
      (g := fun p => h p - maxwellianProjection h p.1) one_le_two
  · -- `‖g[u]‖_𝓗 ≤ C_g` (`eq:corrector-coercivity`) and `‖r‖_𝓗 ≤ C₁ ε^{3/2} ≤ C₁ ε`.
    have hhSM : MemSM h := memSM_of_eq_centeredProfile_sub hb hb_per hφ hu hh
    obtain ⟨-, -, hr, -⟩ := hR ε hε hεle ρ u hρ hφ hu h hh
    have hg := (hcor ε hε u hu).2.2
    have hsε : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 (hεle.trans hεb1)
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hhSM.sub_maxwellianProjection_fst.memLp]
    calc ENNReal.ofReal ε * eLpNorm (kineticCorrector b u (∇ u)) 2 gaussianPhaseMeasure
          + ENNReal.ofReal (Real.sqrt
            (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure))
        ≤ ENNReal.ofReal ε * ENNReal.ofReal (max Cg 0) + ENNReal.ofReal (C₁ * ε) := by
          gcongr
          · exact hg.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          · exact hr.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le hsε) hC₁.le)
      _ = ENNReal.ofReal ((max Cg 0 + C₁) * ε) := by
          rw [← ENNReal.ofReal_mul hε.le,
            ← ENNReal.ofReal_add (mul_nonneg hε.le (le_max_right _ _)) (by positivity)]
          congr 1
          ring

/-- **Part (b), the lower bound for non-constant `b`, for a given `u`** (graph node
`thm:intro-structure#lower`, statement l.390–394, Step 3 of the proof, l.3685–3724): for `n ≥ 2`
and a non-constant `b` there are `c > 0` (the constant `c_b` of `eq:corrector-coercivity`), `C > 0`
(that of `‖r‖_𝓗 ≤ C ε^{3/2}`) and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, with
`c_b' = (c/(2√2)) ‖S‖_{L²} > 0` (`eq:sharp-constant`), such that for `0 < ε ≤ ε_b`, every
normalized smooth solution `ρ` of `eq:stationary-kfp` with centered profile in `𝒮_M` (R1), with
marginal `m`, the normalized smooth solution `u` of `eq:stationary-approx` and the error `h^ε` with
`r = (I − Π) h^ε`:
`‖ε g[u] + r‖_𝓗 ≥ ε ‖g[u]‖_𝓗 − ‖r‖_𝓗 ≥ ε ((c/√2) ‖S‖_{L²} − C ε^{1/2}) ≥ c_b' ε`, and so
`‖ρ − M_b m‖_{L²(M_b⁻¹)} ≥ c_b' ε` (l.3695–3719), where `ε_b` is decreased so that
`C ε_b^{1/2} ≤ c_b'` (l.3714). -/
theorem exists_intro_structure_lower (hn : 2 ≤ n) {b : Vec n → Vec n} (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) (hnc : ¬ ∃ b₀, ∀ x, b x = b₀) :
    ∃ c C εb : ℝ, 0 < c ∧ 0 < C ∧ 0 < εb ∧ εb ≤ 1 ∧
      0 < c / (2 * Real.sqrt 2) * Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume) ∧
      C * Real.sqrt εb ≤
        c / (2 * Real.sqrt 2) * Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u → ∀ h : Vec n × Vec n → ℝ,
      h = (fun p => centeredProfile b ρ p - firstOrderProfile b ε u p) →
        ε * Real.sqrt (∫ p, kineticCorrector b u (∇ u) p ^ 2 ∂gaussianPhaseMeasure)
            - Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
          Real.sqrt (∫ p, (ε * kineticCorrector b u (∇ u) p
            + (h p - maxwellianProjection h p.1)) ^ 2 ∂gaussianPhaseMeasure) ∧
        ε * (c / Real.sqrt 2 * Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume)
            - C * Real.sqrt ε) ≤
          ε * Real.sqrt (∫ p, kineticCorrector b u (∇ u) p ^ 2 ∂gaussianPhaseMeasure)
            - Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ∧
        c / (2 * Real.sqrt 2) * Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume)
            * ε ≤
          ε * (c / Real.sqrt 2 * Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume)
            - C * Real.sqrt ε) ∧
        ENNReal.ofReal (c / (2 * Real.sqrt 2)
            * Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume) * ε) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) := by
  obtain ⟨c, _Cg, hc, hcor⟩ := exists_kineticCorrector_two_sided_bounds hn hb hb_per hb_div
  obtain ⟨C, ε₁, hC, hε₁, hε₁1, hR⟩ := exists_refined_kinetic_error_bounds hn hb hb_per hb_div
  set S := Real.sqrt (∫ x, ∑ i, ∑ j, strainRate b x i j ^ 2 ∂torusVolume)
  have hS : 0 < S := sqrt_integral_sum_sum_strainRate_sq_pos hb hb_per hnc
  set cb := c / (2 * Real.sqrt 2) * S with hcb_def
  have hcb : 0 < cb := mul_pos (div_pos hc (by positivity)) hS
  have hcb2 : c / Real.sqrt 2 * S = 2 * cb := by
    rw [hcb_def]
    ring
  -- The choice `C √ε_b ≤ c_b'` (l.3714).
  have hcC : 0 < cb / C := div_pos hcb hC
  set εb := min ε₁ ((cb / C) ^ 2)
  have hεb : 0 < εb := lt_min hε₁ (pow_pos hcC 2)
  have hchoice : C * Real.sqrt εb ≤ cb := by
    calc C * Real.sqrt εb ≤ C * Real.sqrt ((cb / C) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hC.le
      _ = cb := by
          rw [Real.sqrt_sq hcC.le]
          field_simp
  refine ⟨c, C, εb, hc, hC, hεb, (min_le_left _ _).trans hε₁1, hcb, hchoice,
    fun ε hε hεle ρ u hρ hφ hu h hh => ?_⟩
  have hhSM : MemSM h := memSM_of_eq_centeredProfile_sub hb hb_per hφ hu hh
  have hgSM : MemSM (kineticCorrector b u (∇ u)) := memSM_kineticCorrector hb hb_per hu.1 hu.2.1
  have hrSM : MemSM (fun p => h p - maxwellianProjection h p.1) :=
    hhSM.sub_maxwellianProjection_fst
  obtain ⟨-, -, hr, -⟩ := hR ε hε (hεle.trans (min_le_left _ _)) ρ u hρ hφ hu h hh
  -- `(c/√2) ‖S‖_{L²} ≤ ‖g[u]‖_𝓗` (`eq:corrector-coercivity`, lower half).
  have hgl : c / Real.sqrt 2 * S ≤
      Real.sqrt (∫ p, kineticCorrector b u (∇ u) p ^ 2 ∂gaussianPhaseMeasure) := by
    have := (hcor ε hε u hu).2.1
    rwa [eLpNorm_two_eq_ofReal_sqrt_integral_sq hgSM.memLp,
      ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at this
  -- The reverse triangle inequality in `𝓗`.
  have l1 : ε * Real.sqrt (∫ p, kineticCorrector b u (∇ u) p ^ 2 ∂gaussianPhaseMeasure)
        - Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) ≤
      Real.sqrt (∫ p, (ε * kineticCorrector b u (∇ u) p
        + (h p - maxwellianProjection h p.1)) ^ 2 ∂gaussianPhaseMeasure) :=
    mul_sqrt_integral_sq_sub_le hgSM.memLp hrSM.memLp hε.le
  have l2 : ε * (c / Real.sqrt 2 * S - C * Real.sqrt ε) ≤
      ε * Real.sqrt (∫ p, kineticCorrector b u (∇ u) p ^ 2 ∂gaussianPhaseMeasure)
        - Real.sqrt (∫ p, (h p - maxwellianProjection h p.1) ^ 2 ∂gaussianPhaseMeasure) := by
    linear_combination mul_le_mul_of_nonneg_left hgl hε.le + hr
  have l3 : cb * ε ≤ ε * (c / Real.sqrt 2 * S - C * Real.sqrt ε) := by
    have hk : C * Real.sqrt ε ≤ cb :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hεle) hC.le).trans hchoice
    have hle : cb ≤ c / Real.sqrt 2 * S - C * Real.sqrt ε := by linarith
    calc cb * ε = ε * cb := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hε.le
  refine ⟨l1, l2, l3, ?_⟩
  -- The microscopic identity for the frozen norm.
  have hsum : MemSM (fun p => ε * kineticCorrector b u (∇ u) p
      + (h p - maxwellianProjection h p.1)) := (hgSM.const_mul ε).add hrSM
  obtain ⟨-, h2, h3⟩ := weightedL2Norm_sub_localMaxwellian_mul_marginal hb hb_per hρ hφ hu hh
  rw [h2, h3, eLpNorm_two_eq_ofReal_sqrt_integral_sq hsum.memLp]
  exact ENNReal.ofReal_le_ofReal (l3.trans (l2.trans l1))

/-- **Theorem 1.2 (a) and the upper half of (b), in the frozen norms** (library form of graph node
`thm:intro-structure`, assembled from `#projection` and `#micro-upper`; statement l.367–396): for
`n ≥ 2` there are `C_b > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for
`0 < ε ≤ ε_b`, every normalized smooth solution `ρ` of `eq:stationary-kfp` with centered profile
in `𝒮_M` (R1), with marginal `m`, and every normalized smooth solution `u` of
`eq:stationary-approx`: `‖∫ v ρ dv − (F m − ε ∇ₓm)‖_{L²} ≤ C_b ε²` (`eq:intro-flux`),
`‖m − u‖_{H¹} ≤ C_b ε` (`eq:intro-projection`) and `‖ρ − M_b m‖_{L²(M_b⁻¹)} ≤ C_b ε`. These are
the first conjunct of the frozen `projection_structure` with `ε₀ ≤ 1`. -/
theorem exists_projection_structure_upper (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        torusL2Norm (fun x => flux ρ x -
            (marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x)) ≤
          ENNReal.ofReal (C * ε ^ 2) ∧
        h1Norm (fun x => marginal ρ x - u x) (∇ fun x => marginal ρ x - u x) ≤
          ENNReal.ofReal (C * ε) ∧
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ≤
          ENNReal.ofReal (C * ε) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hε₁1, hP⟩ := exists_intro_structure_projection hn hb hb_per hb_div
  obtain ⟨C₂, ε₂, hC₂, hε₂, -, hM⟩ := exists_intro_structure_micro_upper hn hb hb_per hb_div
  refine ⟨max C₁ C₂, min ε₁ ε₂, lt_max_of_lt_left hC₁, lt_min hε₁ hε₂,
    (min_le_left _ _).trans hε₁1, fun ε hε hεle ρ u hρ hφ hu => ?_⟩
  obtain ⟨-, h2, h3, -, h5⟩ :=
    hP ε hε (hεle.trans (min_le_left _ _)) ρ u hρ hφ hu _ rfl
  obtain ⟨m1, m2, m3⟩ := hM ε hε (hεle.trans (min_le_right _ _)) ρ u hρ hφ hu _ rfl
  refine ⟨h5.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [h2]
    exact h3.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le))
  · rw [m1]
    exact m2.trans (m3.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)))

/-- **Theorem 1.2 (b), the lower bound for a given `u`** (library form of graph node
`thm:intro-structure#lower`, l.390–394 and l.3685–3724): for `n ≥ 2` and a non-constant `b` there
are `c_b' > 0` and `ε_b ∈ (0, 1]`, depending only on `n` and `b`, such that for `0 < ε ≤ ε_b`,
every normalized smooth solution `ρ` of `eq:stationary-kfp` with centered profile in `𝒮_M` (R1),
with marginal `m`, and every normalized smooth solution `u` of `eq:stationary-approx` at the same
`ε`, `‖ρ − M_b m‖_{L²(M_b⁻¹)} ≥ c_b' ε`. The frozen lower conjunct has no `u`; the proof uses
`g[u]` and `r`, so `u` is a hypothesis here (R6). -/
theorem exists_ofReal_mul_le_weightedL2Norm_sub_marginal (hn : 2 ≤ n) {b : Vec n → Vec n}
    (hb : ContDiff ℝ ∞ b) (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    (hnc : ¬ ∃ b₀, ∀ x, b x = b₀) :
    ∃ c ε₁ : ℝ, 0 < c ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ ρ u,
      IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
      IsCorrectedStationaryDensity b ε u →
        ENNReal.ofReal (c * ε) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) := by
  obtain ⟨c, C, εb, -, -, hεb, hεb1, hpos, -, hL⟩ :=
    exists_intro_structure_lower hn hb hb_per hb_div hnc
  exact ⟨_, εb, hpos, hεb, hεb1, fun ε hε hεle ρ u hρ hφ hu =>
    (hL ε hε hεle ρ u hρ hφ hu _ rfl).2.2.2⟩

/-- **Theorem 1.2 under an existence hypothesis for `u_ε`** (library form of the root
`thm:intro-structure`, l.367–396, proof l.3665–3725): for `n ≥ 2` and a smooth, `ℤⁿ`-periodic,
incompressible `b` such that `eq:stationary-approx` has a normalized smooth solution for every
`0 < ε ≤ 1`, the conclusion of the frozen `projection_structure` holds, with the same binders.
The hypothesis is used only in the lower conjunct, which quantifies over `ρ` alone; the existence
theorem `exists_isCorrectedStationaryDensity` discharges it in `exists_projection_structure`. -/
theorem projection_structure_of_exists (hn : 2 ≤ n) (b : Vec n → Vec n) (hb : ContDiff ℝ ∞ b)
    (hb_per : IsPeriodic b) (hb_div : ∀ x, divergence b x = 0)
    (hex : ∀ ε, 0 < ε → ε ≤ 1 → ∃ u, IsCorrectedStationaryDensity b ε u) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ u, IsKineticStationaryDensity b ε ρ →
        MemSM (centeredProfile b ρ) → IsCorrectedStationaryDensity b ε u →
        torusL2Norm (fun x => flux ρ x -
            (marginal ρ x • correctedDrift b ε x - ε • ∇ (marginal ρ) x)) ≤
          ENNReal.ofReal (C * ε ^ 2) ∧
        h1Norm (fun x => marginal ρ x - u x) (∇ fun x => marginal ρ x - u x) ≤
          ENNReal.ofReal (C * ε) ∧
        weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1) ≤
          ENNReal.ofReal (C * ε)) ∧
      ((¬ ∃ b₀, ∀ x, b x = b₀) → ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ρ,
        IsKineticStationaryDensity b ε ρ → MemSM (centeredProfile b ρ) →
        ENNReal.ofReal (c * ε) ≤
          weightedL2Norm b (fun p => ρ p - localMaxwellian b p * marginal ρ p.1)) := by
  obtain ⟨C, ε₀, hC, hε₀, -, hup⟩ := exists_projection_structure_upper hn hb hb_per hb_div
  by_cases hc : ∃ b₀, ∀ x, b x = b₀
  · exact ⟨C, ε₀, hC, hε₀, hup, fun hnc => absurd hc hnc⟩
  · obtain ⟨c, ε₁, hc0, hε₁, hε₁1, hlow⟩ :=
      exists_ofReal_mul_le_weightedL2Norm_sub_marginal hn hb hb_per hb_div hc
    refine ⟨C, min ε₀ ε₁, hC, lt_min hε₀ hε₁, fun ε hε hεle ρ u hρ hφ hu =>
      hup ε hε (hεle.trans (min_le_left _ _)) ρ u hρ hφ hu, fun _ => ⟨c, hc0, ?_⟩⟩
    intro ε hε hεle ρ hρ hφ
    obtain ⟨u, hu⟩ := hex ε hε ((hεle.trans (min_le_right _ _)).trans hε₁1)
    exact hlow ε hε (hεle.trans (min_le_right _ _)) ρ u hρ hφ hu

end StationaryKFP
