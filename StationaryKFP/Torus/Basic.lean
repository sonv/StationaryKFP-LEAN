/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The unit cell of the torus

The open unit cube `(0,1)ⁿ`, which carries the integrals over `𝕋ⁿ`, has volume one, so `dx` on `𝕋ⁿ`
(`torusVolume`) is a probability measure. `volume_unitCube` was first proved in the checks made when
the definitions were approved (2026-11-10), in `StationaryKFP.Examples.ConstantFlow`.
-/

public section

open MeasureTheory Filter Topology Set

namespace StationaryKFP

variable {n : ℕ}

theorem volume_unitCube : volume (unitCube : Set (Vec n)) = 1 := by
  have h : (unitCube : Set (Vec n)) =
      WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ => Ioo (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [h, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
  simp [Real.volume_pi_Ioo]

instance : IsFiniteMeasure (torusVolume : Measure (Vec n)) :=
  ⟨by simp [torusVolume, volume_unitCube]⟩

end StationaryKFP
