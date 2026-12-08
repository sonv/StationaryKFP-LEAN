/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import StationaryKFP.Torus.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# The lattice `ℤⁿ`, the cell `[0,1)ⁿ` and unfolding

The lattice `ℤⁿ ⊆ ℝⁿ`, acting on `ℝⁿ` by translation, and its fundamental domain, the half-open
cell `[0,1)ⁿ` (`ZSpan.fundamentalDomain`). The module unfolds integrals over `ℝⁿ` into lattice
translates of the cell, shows that periodic functions integrable on the cell are locally
integrable, identifies `torusVolume` with Lebesgue measure on the cell, passes almost-everywhere
statements about periodic predicates from the cell to `ℝⁿ`, and builds periodic representatives of
almost-everywhere classes on `𝕋ⁿ`. These are the torus conventions of `main-ndim-projection.tex`
(commit `1f1676f`): `𝕋ⁿ = ℝⁿ/ℤⁿ` with `|𝕋ⁿ| = 1` (l.117–119 and l.640).

The lattice, cell and box sections, the local integrability of periodic functions, and
`unitCube_ae_eq_cell` and `torusVolume_eq_restrict_cell` were private lemmas of
`StationaryKFP.Torus.WeakIntegrationByParts`, which imports them from here. The unfolding
against a compactly supported weight and the periodic representatives serve
`StationaryKFP.Torus.WeakCompactness`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

namespace StationaryKFP

variable {n : ℕ}

/-! ### The lattice `ℤⁿ` and the cell `[0,1)ⁿ` -/

/-- The standard basis of `ℝⁿ`. -/
noncomputable abbrev stdBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Vec n) :=
  PiLp.basisFun 2 ℝ (Fin n)

/-- The lattice `ℤⁿ ⊆ ℝⁿ`, acting on `ℝⁿ` by translation. -/
noncomputable abbrev lattice (n : ℕ) : AddSubgroup (Vec n) :=
  (Submodule.span ℤ (Set.range (stdBasis n))).toAddSubgroup

/-- The lattice `ℤⁿ` is countable. -/
theorem countable_lattice : Countable (lattice n) :=
  inferInstanceAs (Countable (Submodule.span ℤ (Set.range (stdBasis n))))

/-- The half-open unit cube `[0,1)ⁿ`, a fundamental domain of `ℤⁿ`. -/
noncomputable abbrev cell (n : ℕ) : Set (Vec n) := ZSpan.fundamentalDomain (stdBasis n)

/-- The cell `[0,1)ⁿ` is a fundamental domain of the lattice `ℤⁿ` acting by translation. -/
theorem isAddFundamentalDomain_cell : IsAddFundamentalDomain (lattice n) (cell n) volume :=
  ZSpan.isAddFundamentalDomain' (stdBasis n) volume

/-- A point lies in the cell `[0,1)ⁿ` iff each of its coordinates lies in `[0,1)`. -/
theorem mem_cell {x : Vec n} : x ∈ cell n ↔ ∀ i, x i ∈ Ico (0 : ℝ) 1 := by
  simp [cell, ZSpan.mem_fundamentalDomain]

/-- The cell is measurable. -/
theorem measurableSet_cell : MeasurableSet (cell n) :=
  ZSpan.fundamentalDomain_measurableSet _

/-- The integer vector of a sum is the sum of the integer vectors. -/
theorem latticeVec_add (z w : Fin n → ℤ) :
    latticeVec (z + w) = latticeVec z + latticeVec w := by
  ext i
  simp [latticeVec]

/-- The lattice consists exactly of the integer vectors `latticeVec z`. -/
theorem mem_lattice_iff {v : Vec n} :
    v ∈ lattice n ↔ ∃ z : Fin n → ℤ, latticeVec z = v := by
  change v ∈ Submodule.span ℤ (Set.range (stdBasis n)) ↔ _
  rw [Module.Basis.mem_span_iff_repr_mem ℤ (stdBasis n) v]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    ext i
    simpa [latticeVec] using hz i
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, by simp [latticeVec]⟩

/-- The integer vectors `ℤⁿ` parametrize the lattice. -/
noncomputable def latticeEquiv : (Fin n → ℤ) ≃ lattice n :=
  Equiv.ofBijective (fun z => ⟨latticeVec z, mem_lattice_iff.2 ⟨z, rfl⟩⟩)
    ⟨fun z w h => by
      funext i
      have := congrArg (fun v : lattice n => (v : Vec n) i) h
      simpa [latticeVec] using this,
     fun ℓ => by
      obtain ⟨z, hz⟩ := mem_lattice_iff.1 ℓ.2
      exact ⟨z, Subtype.ext hz⟩⟩

/-- The lattice point `latticeEquiv z` is the integer vector `latticeVec z`. -/
theorem coe_latticeEquiv (z : Fin n → ℤ) :
    (latticeEquiv z : Vec n) = latticeVec z := rfl

/-- A `ℤⁿ`-periodic function is invariant under the lattice action. -/
theorem isPeriodic_vadd {β : Type*} {F : Vec n → β} (hF : IsPeriodic F)
    (ℓ : lattice n) (x : Vec n) : F (ℓ +ᵥ x) = F x := by
  obtain ⟨z, hz⟩ := mem_lattice_iff.1 ℓ.2
  rw [AddSubgroup.vadd_def, vadd_eq_add, ← hz, add_comm (latticeVec z) x, hF]

/-- Unfolding an integral over `ℝⁿ` into the lattice translates of the cell. -/
theorem integral_eq_tsum_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec n → E} (hf : Integrable f) :
    ∫ x, f x = ∑' z : Fin n → ℤ, ∫ x in cell n, f (x + latticeVec z) := by
  have := countable_lattice (n := n)
  rw [isAddFundamentalDomain_cell.integral_eq_tsum'' f hf, ← latticeEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [AddSubgroup.vadd_def, vadd_eq_add, coe_latticeEquiv, add_comm (latticeVec z)]

/-- Every point is a lattice translate of a point of the cell. -/
theorem sub_latticeVec_floor_mem_cell (y : Vec n) :
    y - latticeVec (fun i => ⌊y i⌋) ∈ cell n := by
  rw [mem_cell]
  intro i
  simp only [PiLp.sub_apply, latticeVec, Int.self_sub_floor]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Points of the cell have norm at most `n`. -/
theorem norm_le_of_mem_cell {x : Vec n} (hx : x ∈ cell n) : ‖x‖ ≤ n := by
  rw [mem_cell] at hx
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have := hx i
          rw [Real.norm_eq_abs, abs_of_nonneg this.1]
          nlinarith [this.1, this.2]
      _ = n := by simp
      _ ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    _ = n := Real.sqrt_sq (Nat.cast_nonneg n)

/-! ### Finite boxes of lattice vectors -/

/-- The integer vectors with entries in `[-K, K]`. -/
def box (K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K

/-- If `‖x‖ ≤ A` and `‖x + z‖ ≤ ρ`, then `z` lies in the box of half-width `⌈A + ρ⌉`. -/
theorem mem_box_of_norm_le {x : Vec n} {z : Fin n → ℤ} {A ρ : ℝ} (hx : ‖x‖ ≤ A)
    (hxz : ‖x + latticeVec z‖ ≤ ρ) : z ∈ box ⌈A + ρ⌉₊ := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : |(z i : ℝ)| ≤ ‖latticeVec z‖ := by
    have := PiLp.norm_apply_le (latticeVec z) i
    simpa [latticeVec, Real.norm_eq_abs] using this
  have h2 : ‖latticeVec z‖ ≤ ρ + A := by
    calc ‖latticeVec z‖ = ‖(x + latticeVec z) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + latticeVec z‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ρ + A := add_le_add hxz hx
  have h3 : |(z i : ℝ)| ≤ (⌈A + ρ⌉₊ : ℝ) := by
    linarith [Nat.le_ceil (A + ρ)]
  have h4 : |z i| ≤ (⌈A + ρ⌉₊ : ℤ) := by exact_mod_cast h3
  exact abs_le.1 h4

/-! ### Periodic functions are locally integrable -/

/-- A periodic function is integrable on every lattice translate of the cell. -/
theorem integrableOn_vadd_cell {E : Type*} [NormedAddCommGroup E] {F : Vec n → E}
    (hF : IsPeriodic F) (hFi : IntegrableOn F (cell n)) (ℓ : lattice n) :
    IntegrableOn F (ℓ +ᵥ cell n) :=
  have := countable_lattice (n := n)
  (isAddFundamentalDomain_cell.integrableOn_iff (isAddFundamentalDomain_cell.vadd ℓ)
    (isPeriodic_vadd hF)).1 hFi

/-- A periodic function that is integrable on the cell is locally integrable on `ℝⁿ`. -/
theorem locallyIntegrable_of_isPeriodic {E : Type*} [NormedAddCommGroup E]
    {F : Vec n → E} (hF : IsPeriodic F) (hFi : IntegrableOn F (cell n)) :
    LocallyIntegrable F := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine IntegrableOn.mono_set ?_ hR
  have hsub : Metric.closedBall (0 : Vec n) R ⊆
      ⋃ z ∈ box (n := n) ⌈(n : ℝ) + R⌉₊, (latticeEquiv z +ᵥ cell n : Set (Vec n)) := by
    intro y hy
    have hcell := sub_latticeVec_floor_mem_cell y
    refine mem_iUnion₂.2 ⟨fun i => ⌊y i⌋, ?_, ?_⟩
    · refine mem_box_of_norm_le (x := y - latticeVec fun i => ⌊y i⌋)
        (norm_le_of_mem_cell hcell) ?_
      simpa [mem_closedBall_zero_iff] using hy
    · rw [mem_vadd_set_iff_neg_vadd_mem, AddSubgroup.vadd_def, vadd_eq_add]
      convert hcell using 1
      simp [coe_latticeEquiv, neg_add_eq_sub]
  refine IntegrableOn.mono_set ?_ hsub
  exact integrableOn_finset_iUnion.2 fun z _ => integrableOn_vadd_cell hF hFi _

/-! ### The cell carries `torusVolume` -/

/-- The open unit cube and the half-open cell differ by a null set. -/
theorem unitCube_ae_eq_cell : (unitCube : Set (Vec n)) =ᵐ[volume] cell n := by
  have h1 : (unitCube : Set (Vec n)) = WithLp.ofLp ⁻¹' Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x
    simp [unitCube]
  have h2 : cell n = WithLp.ofLp ⁻¹' Set.pi univ fun _ => Ico (0 : ℝ) 1 := by
    ext x
    simp
  have h3 : (Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) =ᵐ[volume]
      Set.pi univ fun _ => Ico (0 : ℝ) 1 := by
    have hoo := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    have hco := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    simp only [Pi.zero_apply, Pi.one_apply] at hoo hco
    rw [volume_pi]
    exact hoo.trans hco.symm
  rw [h1, h2]
  exact (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_ae_eq h3

/-- `torusVolume` is Lebesgue measure restricted to the cell `[0,1)ⁿ`. -/
theorem torusVolume_eq_restrict_cell :
    (torusVolume : Measure (Vec n)) = volume.restrict (cell n) :=
  Measure.restrict_congr_set unitCube_ae_eq_cell

/-- The open unit cube is measurable. -/
theorem measurableSet_unitCube : MeasurableSet (unitCube : Set (Vec n)) := by
  have h : (unitCube : Set (Vec n)) = WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x
    simp [unitCube]
  rw [h]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage (WithLp.measurable_ofLp 2 _)

/-- Integrability on the cell is integrability for `torusVolume`. -/
theorem integrableOn_cell_iff {E : Type*} [NormedAddCommGroup E] {F : Vec n → E} :
    IntegrableOn F (cell n) ↔ Integrable F torusVolume := by
  rw [IntegrableOn, torusVolume_eq_restrict_cell]

/-- A function that is square integrable on `𝕋ⁿ` is integrable on the cell. -/
theorem integrableOn_cell_of_memLp {E : Type*} [NormedAddCommGroup E] {F : Vec n → E}
    (hF : MemLp F 2 torusVolume) : IntegrableOn F (cell n) :=
  integrableOn_cell_iff.2 (hF.integrable one_le_two)

/-! ### Unfolding against a compactly supported weight -/

/-- **Unfolding onto `𝕋ⁿ`.** For `g` continuous with compact support there is a finite set `B` of
lattice vectors with `∫_{ℝⁿ} g F = ∑_{z ∈ B} ∫_{𝕋ⁿ} g(· + z) F` for every periodic `F` that is
integrable on the cell. -/
theorem exists_finset_integral_mul_eq_sum {g : Vec n → ℝ} (hg : Continuous g)
    (hg_supp : HasCompactSupport g) :
    ∃ B : Finset (Fin n → ℤ), ∀ F : Vec n → ℝ, IsPeriodic F → IntegrableOn F (cell n) →
      ∫ x, g x * F x = ∑ z ∈ B, ∫ x, g (x + latticeVec z) * F x ∂torusVolume := by
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall 0
  refine ⟨box ⌈(n : ℝ) + R⌉₊, fun F hF hFi => ?_⟩
  have hint : Integrable (fun x => g x * F x) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_of_isPeriodic hF hFi).integrable_smul_left_of_hasCompactSupport hg
        hg_supp
  rw [integral_eq_tsum_cell hint, torusVolume_eq_restrict_cell]
  have hF' : ∀ z x, F (x + latticeVec z) = F x := hF
  have hzero : ∀ x ∈ cell n, ∀ z ∉ box (n := n) ⌈(n : ℝ) + R⌉₊, g (x + latticeVec z) = 0 := by
    intro x hx z hz
    by_contra hne
    apply hz
    have hmem : x + latticeVec z ∈ tsupport g := subset_tsupport _ hne
    exact mem_box_of_norm_le (norm_le_of_mem_cell hx)
      (by simpa [mem_closedBall_zero_iff] using hR hmem)
  calc ∑' z, ∫ x in cell n, g (x + latticeVec z) * F (x + latticeVec z)
      = ∑' z, ∫ x in cell n, g (x + latticeVec z) * F x := by simp only [hF']
    _ = ∑ z ∈ box ⌈(n : ℝ) + R⌉₊, ∫ x in cell n, g (x + latticeVec z) * F x := by
        refine tsum_eq_sum fun z hz => setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        rw [hzero x hx z hz, zero_mul]

/-! ### Almost everywhere on the cell, for periodic predicates -/

/-- For a `ℤⁿ`-periodic predicate, almost everywhere on `𝕋ⁿ` implies almost everywhere on
`ℝⁿ`. -/
theorem ae_of_ae_torusVolume {P : Vec n → Prop}
    (hP : ∀ (z : Fin n → ℤ) (x : Vec n), P (x + latticeVec z) ↔ P x)
    (h : ∀ᵐ x ∂torusVolume, P x) : ∀ᵐ x, P x := by
  have := countable_lattice (n := n)
  rw [ae_iff]
  refine isAddFundamentalDomain_cell.measure_zero_of_invariant _ (fun ℓ => ?_) ?_
  · ext x
    obtain ⟨z, hz⟩ := mem_lattice_iff.1 ℓ.2
    rw [mem_vadd_set_iff_neg_vadd_mem, AddSubgroup.vadd_def, vadd_eq_add, AddSubgroup.coe_neg,
      ← hz]
    simp only [mem_ofPred_eq]
    have e : -latticeVec z + x = x + latticeVec (-z) := by
      rw [add_comm]
      congr 1
      ext i
      simp [latticeVec]
    rw [e, hP]
  · rw [torusVolume_eq_restrict_cell, ae_iff, Measure.restrict_apply' measurableSet_cell] at h
    exact h

/-! ### Periodic representatives -/

/-- The coordinatewise fractional part, a map onto the cell `[0,1)ⁿ`. -/
noncomputable def fractVec (x : Vec n) : Vec n := WithLp.toLp 2 fun i => Int.fract (x i)

/-- The coordinatewise fractional part is measurable. -/
theorem measurable_fractVec : Measurable (fractVec : Vec n → Vec n) := by
  unfold fractVec
  fun_prop

/-- The coordinatewise fractional part is invariant under integer translations. -/
theorem fractVec_add_latticeVec (x : Vec n) (z : Fin n → ℤ) :
    fractVec (x + latticeVec z) = fractVec x := by
  simp [fractVec, latticeVec, Int.fract_add_intCast]

/-- The coordinatewise fractional part is the identity on the open unit cube. -/
theorem fractVec_of_mem_unitCube {x : Vec n} (hx : x ∈ unitCube) : fractVec x = x := by
  ext i
  simp only [fractVec]
  exact Int.fract_eq_self.2 ⟨(hx i).1.le, (hx i).2⟩

/-- The periodic representative of an almost-everywhere class on `𝕋ⁿ`: a strongly measurable
version of `f` on the unit cube, extended periodically. -/
noncomputable def periodicRep {β : Type*} [TopologicalSpace β] (f : Vec n → β)
    (hf : AEStronglyMeasurable f torusVolume) : Vec n → β :=
  hf.mk f ∘ fractVec

/-- The periodic representative is `ℤⁿ`-periodic. -/
theorem isPeriodic_periodicRep {β : Type*} [TopologicalSpace β] (f : Vec n → β)
    (hf : AEStronglyMeasurable f torusVolume) : IsPeriodic (periodicRep f hf) := fun z x => by
  simp [periodicRep, fractVec_add_latticeVec]

/-- The periodic representative agrees with `f` almost everywhere on `𝕋ⁿ`. -/
theorem periodicRep_ae_eq {β : Type*} [TopologicalSpace β] (f : Vec n → β)
    (hf : AEStronglyMeasurable f torusVolume) : periodicRep f hf =ᵐ[torusVolume] f := by
  filter_upwards [ae_restrict_mem measurableSet_unitCube, hf.ae_eq_mk] with x hx hmk
  simp [periodicRep, fractVec_of_mem_unitCube hx, hmk]

/-- The periodic representative is strongly measurable. -/
theorem stronglyMeasurable_periodicRep {β : Type*} [TopologicalSpace β] (f : Vec n → β)
    (hf : AEStronglyMeasurable f torusVolume) : StronglyMeasurable (periodicRep f hf) :=
  hf.stronglyMeasurable_mk.comp_measurable measurable_fractVec

end StationaryKFP
