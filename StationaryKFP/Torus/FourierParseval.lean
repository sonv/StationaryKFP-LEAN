/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Torus.FourierBasic
public import StationaryKFP.Torus.Lattice
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import StationaryKFP.Torus.Basic
import StationaryKFP.Torus.FourierSeries
import StationaryKFP.Torus.H1

/-!
# Parseval's identity on the cell and the box truncations

Infrastructure, no graph node (source `main-ndim-projection.tex` at commit `1f1676f`). For
`f : ℝⁿ → ℂ` square integrable on the cell:
* `hasSum_sq_norm_torusFourierCoeff`: Parseval's identity `Σ_k |f̂(k)|² = ∫_{𝕋ⁿ} |f|²`;
* `torusFourierCoeff_sum_mul_torusFourier`: the coefficients of `Σ_{m ∈ s} c_m e_m` are `c` on
  `s` and `0` off it;
* `tendsto_integral_norm_sub_sum_box_sq`: `∫_{𝕋ⁿ} |f − Σ_{k ∈ box N} f̂(k) e_k|² → 0`.

This is infrastructure for ruling R6's route "smooth functions first, then one density lemma": the
density lemma of `StationaryKFP.Torus.H1Density`, the approximation the source invokes at
l.2068–2069, approximates by these box truncations. Nothing uses a mollifier library or outside
code.

Parseval is transferred from Mathlib's `UnitAddTorus.hasSum_sq_mFourierCoeff`
(`Mathlib/Analysis/Fourier/AddCircleMulti.lean`) along the map `boxRep` that sends a point of
`UnitAddTorus (Fin n)` to its representative in the box `(0, 1]ⁿ` of `ℝⁿ`
(`UnitAddTorus.measurableEquivPiIoc`, then `Subtype.val` and `WithLp.toLp`). It is a measurable
embedding and measure preserving from `Measure.pi fun _ => AddCircle.haarAddCircle` to
`torusVolume`, since the box and the open cube differ by a null set, so integrals over the torus
are integrals over the cell (`MeasurePreserving.integral_comp`). That file's measure on
`UnitAddCircle` is a local instance; this module uses Mathlib's `UnitAddTorus` Fourier theory only
through the explicit measure `Measure.pi fun _ => AddCircle.haarAddCircle`. No periodicity of `f`
is needed: only its values on the cell enter.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace StationaryKFP

variable {n : ℕ}

/-! ### The transfer to `UnitAddTorus` -/

/-- The measure of `Mathlib/Analysis/Fourier/AddCircleMulti.lean` on `UnitAddTorus (Fin n)`. -/
private noncomputable abbrev torusMeasure (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The box `(0, 1]ⁿ`, in the form of `UnitAddTorus.measurableEquivPiIoc`. -/
private abbrev boxIoc (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Ioc ((fun _ : Fin n => (0 : ℝ)) i) ((fun _ : Fin n => (0 : ℝ)) i + 1)}

/-- The box `(0, 1]ⁿ` is measurable. -/
private theorem measurableSet_boxIoc : MeasurableSet (boxIoc n) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

/-- The representative in the box `(0, 1]ⁿ` of a point of `UnitAddTorus (Fin n)`, as a point
of `ℝⁿ`. -/
private noncomputable def boxRep (t : UnitAddTorus (Fin n)) : Vec n :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => (0 : ℝ)) t).1

/-- The box `(0, 1]ⁿ` and the open cube `toLp ⁻¹' unitCube` differ by a null set. -/
private theorem restrict_boxIoc :
    (volume : Measure (Fin n → ℝ)).restrict (boxIoc n) =
      volume.restrict (WithLp.toLp 2 ⁻¹' (unitCube : Set (Vec n))) := by
  have hset : boxIoc n = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by
    ext x
    simp
  have h2 : (WithLp.toLp 2 ⁻¹' (unitCube : Set (Vec n))) =
      Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext y
    show (∀ i, (WithLp.toLp 2 y : Vec n) i ∈ Ioo (0 : ℝ) 1) ↔ y ∈ Set.pi univ fun _ => Ioo 0 1
    simp
  have h3 : (Set.pi univ fun _ => Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Set.pi univ fun _ => Ioc (0 : ℝ) 1 : Set (Fin n → ℝ)) := by
    have hoo := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    have hoc := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    simp only [Pi.zero_apply, Pi.one_apply] at hoo hoc
    rw [volume_pi]
    exact hoo.trans hoc.symm
  rw [hset, h2]
  exact Measure.restrict_congr_set h3.symm

/-- `boxRep` carries the measure of `UnitAddTorus (Fin n)` to `torusVolume`. -/
private theorem measurePreserving_boxRep :
    MeasurePreserving (boxRep (n := n)) (torusMeasure n) torusVolume := by
  have h1 : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => (0 : ℝ)))
      (torusMeasure n) (Measure.comap Subtype.val volume) :=
    UnitAddTorus.measurePreserving_equivPiIoc (d := Fin n) fun _ => 0
  have h2 : MeasurePreserving (Subtype.val : boxIoc n → (Fin n → ℝ))
      (Measure.comap Subtype.val volume)
      (volume.restrict (WithLp.toLp 2 ⁻¹' (unitCube : Set (Vec n)))) := by
    rw [← restrict_boxIoc]
    exact measurePreserving_subtype_coe measurableSet_boxIoc
  have h3 : MeasurePreserving (WithLp.toLp 2)
      (volume.restrict (WithLp.toLp 2 ⁻¹' (unitCube : Set (Vec n)))) torusVolume :=
    (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding unitCube
  exact h3.comp (h2.comp h1)

/-- `boxRep` is a measurable embedding. -/
private theorem measurableEmbedding_boxRep : MeasurableEmbedding (boxRep (n := n)) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe measurableSet_boxIoc).comp
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => (0 : ℝ))).measurableEmbedding)

/-- The character `mFourier k` at the class of `x` is `e_k (toLp x)`. -/
private theorem mFourier_coe (k : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) =
      torusFourier k (WithLp.toLp 2 x) := by
  have hin : ⟪latticeVec k, WithLp.toLp 2 x⟫ = ∑ i, (k i : ℝ) * x i := by
    show ⟪(WithLp.toLp 2 fun i => (k i : ℝ) : Vec n), WithLp.toLp 2 x⟫ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  show ∏ i, fourier (k i) ((x i : ℝ) : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I *
    (⟪latticeVec k, WithLp.toLp 2 x⟫ : ℂ))
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum, hin]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The character `mFourier k` at `t` is `e_k` at the representative `boxRep t`. -/
private theorem mFourier_eq_torusFourier_boxRep (k : Fin n → ℤ) (t : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k t = torusFourier k (boxRep t) := by
  have ht : (fun i => (((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => (0 : ℝ)) t).1 i :
      ℝ) : UnitAddCircle)) = t := by
    funext i
    exact AddCircle.coe_equivIoc
  conv_lhs => rw [← ht]
  exact mFourier_coe k _

/-- The boxes increase. -/
private theorem box_mono {K K' : ℕ} (h : K ≤ K') : (box K : Finset (Fin n → ℤ)) ⊆ box K' := by
  intro k hk
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  intro i
  have hi := hk i
  constructor <;> omega

/-- Every integer vector lies in some box. -/
private theorem exists_mem_box (k : Fin n → ℤ) : ∃ K : ℕ, k ∈ box K :=
  ⟨_, mem_box_of_norm_le (x := 0) (A := 0) (ρ := ‖latticeVec k‖) (by simp) (by simp)⟩

/-! ### Parseval's identity and the box truncations -/

/-- **Parseval's identity on the cell** (infrastructure, no graph node): for `f : ℝⁿ → ℂ` square
integrable on `𝕋ⁿ`, `Σ_k |f̂(k)|² = ∫_{𝕋ⁿ} |f|²`. No periodicity is needed: only the values of
`f` on the open cube enter. Route: `F = f ∘ toLp ∘ (val ∘ measurableEquivPiIoc 0)` on
`UnitAddTorus (Fin n)` is square integrable for the measure of
`Mathlib/Analysis/Fourier/AddCircleMulti.lean` (`UnitAddTorus.measurePreserving_equivPiIoc`,
`PiLp.volume_preserving_toLp`, and the null difference of the box `(0, 1]ⁿ` and the open cube of
`torusVolume`), its coefficients are `f̂` (`UnitAddTorus.mFourierCoeff_eq_integral` with
`a = 0`, where `equivIoc 1 0` is the identity on `(0, 1]`), and its squared `L²` norm is
`∫_{𝕋ⁿ} |f|²` (`UnitAddTorus.integral_preimage`); then `UnitAddTorus.hasSum_sq_mFourierCoeff`.
That file's measure on `UnitAddCircle` is a *local* instance (`AddCircle.haarAddCircle`): work
with `Measure.pi fun _ => AddCircle.haarAddCircle` explicitly. -/
theorem hasSum_sq_norm_torusFourierCoeff {f : Vec n → ℂ} (hf : MemLp f 2 torusVolume) :
    HasSum (fun k => ‖torusFourierCoeff f k‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂torusVolume) := by
  have hΦ := measurePreserving_boxRep (n := n)
  have hemb := measurableEmbedding_boxRep (n := n)
  have hF : MemLp (f ∘ boxRep) 2 (torusMeasure n) := hf.comp_measurePreserving hΦ
  have hae := hF.coeFn_toLp
  have hP : HasSum (fun k => ‖UnitAddTorus.mFourierCoeff (⇑(hF.toLp (f ∘ boxRep))) k‖ ^ 2)
      (∫ t, ‖(hF.toLp (f ∘ boxRep)) t‖ ^ 2 ∂(torusMeasure n)) :=
    UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin n) (hF.toLp (f ∘ boxRep))
  have hcoef : ∀ k, UnitAddTorus.mFourierCoeff (⇑(hF.toLp (f ∘ boxRep))) k =
      torusFourierCoeff f k := by
    intro k
    calc UnitAddTorus.mFourierCoeff (⇑(hF.toLp (f ∘ boxRep))) k
        = ∫ t, UnitAddTorus.mFourier (-k) t • (hF.toLp (f ∘ boxRep)) t ∂(torusMeasure n) :=
          rfl
      _ = ∫ t, torusFourier (-k) (boxRep t) * f (boxRep t) ∂(torusMeasure n) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with t ht
          rw [ht, smul_eq_mul, mFourier_eq_torusFourier_boxRep]
          rfl
      _ = torusFourierCoeff f k := hΦ.integral_comp hemb fun x => torusFourier (-k) x * f x
  have hnorm : ∫ t, ‖(hF.toLp (f ∘ boxRep)) t‖ ^ 2 ∂(torusMeasure n) =
      ∫ x, ‖f x‖ ^ 2 ∂torusVolume := by
    calc ∫ t, ‖(hF.toLp (f ∘ boxRep)) t‖ ^ 2 ∂(torusMeasure n)
        = ∫ t, ‖f (boxRep t)‖ ^ 2 ∂(torusMeasure n) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with t ht
          rw [ht]
          rfl
      _ = ∫ x, ‖f x‖ ^ 2 ∂torusVolume := hΦ.integral_comp hemb fun x => ‖f x‖ ^ 2
  have e : (fun k => ‖UnitAddTorus.mFourierCoeff (⇑(hF.toLp (f ∘ boxRep))) k‖ ^ 2) =
      fun k => ‖torusFourierCoeff f k‖ ^ 2 := funext fun k => by rw [hcoef k]
  rw [e, hnorm] at hP
  exact hP

/-- **The coefficients of a finite Fourier sum** (infrastructure, no graph node): the coefficients
of `Σ_{m ∈ s} c_m e_m` are `c` on `s` and `0` off it. Route: linearity of the integral (each term
is continuous, so integrable on the cell), `e_{−k} e_m = e_{m − k}` (`torusFourier_add`) and the
orthogonality `∫ e_j = [j = 0]` (`integral_torusFourier`, `Torus/FourierSeries`). -/
theorem torusFourierCoeff_sum_mul_torusFourier (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (k : Fin n → ℤ) :
    torusFourierCoeff (fun x => ∑ m ∈ s, c m * torusFourier m x) k =
      if k ∈ s then c k else 0 := by
  have hint : ∀ m ∈ s, Integrable (fun x => torusFourier (-k) x * (c m * torusFourier m x))
      torusVolume := fun m _ =>
    (memLp_torus_of_continuous ((contDiff_torusFourier (-k)).continuous.mul
      (continuous_const.mul (contDiff_torusFourier m).continuous))).integrable one_le_two
  calc torusFourierCoeff (fun x => ∑ m ∈ s, c m * torusFourier m x) k
      = ∫ x, ∑ m ∈ s, torusFourier (-k) x * (c m * torusFourier m x) ∂torusVolume := by
        show ∫ x, torusFourier (-k) x * ∑ m ∈ s, c m * torusFourier m x ∂torusVolume = _
        simp only [Finset.mul_sum]
    _ = ∑ m ∈ s, ∫ x, torusFourier (-k) x * (c m * torusFourier m x) ∂torusVolume :=
        integral_finsetSum s hint
    _ = ∑ m ∈ s, c m * (if -k + m = 0 then 1 else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_torusFourier (-k + m), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show torusFourier (-k) x * (c m * torusFourier m x) = c m * torusFourier (-k + m) x
        rw [torusFourier_add]
        ring
    _ = if k ∈ s then c k else 0 := by
        simp only [neg_add_eq_zero, mul_ite, mul_one, mul_zero]
        exact Finset.sum_ite_eq s k c

/-- **`L²` convergence of the box truncations** (infrastructure, no graph node): for every
`f ∈ L²(𝕋ⁿ)`, `∫_{𝕋ⁿ} |f − Σ_{k ∈ box N} f̂(k) e_k|² → 0`. Route: Parseval for
`g_N = f − S_N f`, whose coefficients are `f̂` off `box N` and `0` on it (the previous target), so
`∫ |g_N|² = Σ_{k ∉ box N} |f̂(k)|²`; this tends to `0` by `tendsto_tsum_compl_atTop_zero`
composed with `N ↦ box N`, which tends to `atTop` in `Finset (Fin n → ℤ)`. -/
theorem tendsto_integral_norm_sub_sum_box_sq {f : Vec n → ℂ} (hf : MemLp f 2 torusVolume) :
    Tendsto (fun N : ℕ => ∫ x, ‖f x - ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x‖ ^ 2
      ∂torusVolume) atTop (𝓝 0) := by
  have hpar := hasSum_sq_norm_torusFourierCoeff hf
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ box N, ‖torusFourierCoeff f k‖ ^ 2) atTop
      (𝓝 (∫ x, ‖f x‖ ^ 2 ∂torusVolume)) :=
    hpar.comp (tendsto_atTop_finset_of_monotone (fun _ _ h => box_mono h) exists_mem_box)
  have heq : ∀ N : ℕ, ∫ x, ‖f x - ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x‖ ^ 2
      ∂torusVolume =
        (∫ x, ‖f x‖ ^ 2 ∂torusVolume) - ∑ k ∈ box N, ‖torusFourierCoeff f k‖ ^ 2 := by
    intro N
    have hS : Continuous fun x => ∑ k ∈ box N, torusFourierCoeff f k * torusFourier k x :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (contDiff_torusFourier k).continuous
    have hg : HasSum (fun k => ‖torusFourierCoeff
        (fun x => f x - ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x) k‖ ^ 2)
        (∫ x, ‖f x - ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x‖ ^ 2
          ∂torusVolume) :=
      hasSum_sq_norm_torusFourierCoeff (hf.sub (memLp_torus_of_continuous hS))
    have hc : ∀ k, torusFourierCoeff
        (fun x => f x - ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x) k =
          torusFourierCoeff f k - if k ∈ box N then torusFourierCoeff f k else 0 := by
      intro k
      have he : Continuous (torusFourier (-k)) := (contDiff_torusFourier (-k)).continuous
      rw [← torusFourierCoeff_sum_mul_torusFourier (box N) (torusFourierCoeff f) k]
      show ∫ x, torusFourier (-k) x * (f x - ∑ m ∈ box N, torusFourierCoeff f m *
          torusFourier m x) ∂torusVolume = (∫ x, torusFourier (-k) x * f x ∂torusVolume) -
        ∫ x, torusFourier (-k) x * ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x
          ∂torusVolume
      have h1 : Integrable (fun x => torusFourier (-k) x * f x) torusVolume :=
        (memLp_torus_of_continuous he).integrable_mul hf
      have h2 : Integrable (fun x => torusFourier (-k) x *
          ∑ m ∈ box N, torusFourierCoeff f m * torusFourier m x) torusVolume :=
        (memLp_torus_of_continuous (he.mul hS)).integrable one_le_two
      rw [← integral_sub h1 h2]
      simp only [mul_sub]
    have hfin : HasSum (fun k => if k ∈ box N then ‖torusFourierCoeff f k‖ ^ 2 else 0)
        (∑ k ∈ box N, ‖torusFourierCoeff f k‖ ^ 2) := by
      have h : HasSum (fun k => if k ∈ box N then ‖torusFourierCoeff f k‖ ^ 2 else 0)
          (∑ k ∈ box N, if k ∈ box N then ‖torusFourierCoeff f k‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun k hk => by simp only [hk, ↓reduceIte]
      have e : (∑ k ∈ box N, if k ∈ box N then ‖torusFourierCoeff f k‖ ^ 2 else 0) =
          ∑ k ∈ box N, ‖torusFourierCoeff f k‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte]
      rwa [e] at h
    have hsum := hg.add hfin
    have e : (fun k => ‖torusFourierCoeff (fun x => f x - ∑ m ∈ box N, torusFourierCoeff f m *
        torusFourier m x) k‖ ^ 2 + if k ∈ box N then ‖torusFourierCoeff f k‖ ^ 2 else 0) =
          fun k => ‖torusFourierCoeff f k‖ ^ 2 := by
      funext k
      rw [hc k]
      split_ifs <;> simp
    rw [e] at hsum
    have h := hsum.unique hpar
    linarith
  refine (tendsto_congr heq).2 ?_
  have h := hpart.const_sub (∫ x, ‖f x‖ ^ 2 ∂torusVolume)
  rwa [sub_self] at h

end StationaryKFP
