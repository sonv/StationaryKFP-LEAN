/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Sharp stationary diffusion approximation for Langevin dynamics: definitions

The source-facing definitions behind the main theorems of Y. Mori, C. Sintavanuruk and
T.-S. Van, *Sharp stationary diffusion approximation for Langevin dynamics in arbitrary
dimension* (source: `main-ndim-projection.tex` at commit `1f1676f`). The authors approved them on
2026-11-10 together with the frozen statements in `StationaryKFP/Frozen/`, and
`frozen-definitions.json` binds the bytes of this file. Changing a definition here changes the
meaning of those statements, so it requires an author-approved versioned successor.

The torus `𝕋ⁿ = ℝⁿ/ℤⁿ` is realized by `ℤⁿ`-periodic functions on `ℝⁿ = EuclideanSpace ℝ (Fin n)`;
integrals over `𝕋ⁿ` are integrals over the open unit cube `(0,1)ⁿ`, which has volume `1`.
Phase-space points are pairs `(x, v) : ℝⁿ × ℝⁿ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient Laplacian RealInnerProductSpace

noncomputable section

namespace StationaryKFP

/-- `ℝⁿ` with its Euclidean inner product and norm. -/
abbrev Vec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## The torus -/

/-- The integer vector `z ∈ ℤⁿ`, as a point of `ℝⁿ`. -/
def latticeVec (z : Fin n → ℤ) : Vec n := WithLp.toLp 2 fun i => (z i : ℝ)

/-- `f` is `ℤⁿ`-periodic, i.e. a function on `𝕋ⁿ = ℝⁿ/ℤⁿ`. -/
def IsPeriodic {β : Type*} (f : Vec n → β) : Prop :=
  ∀ (z : Fin n → ℤ) (x : Vec n), f (x + latticeVec z) = f x

/-- `f(x, v)` is `ℤⁿ`-periodic in the position `x`, i.e. a function on `𝕋ⁿ × ℝⁿ`. -/
def IsPeriodicInPosition {β : Type*} (f : Vec n × Vec n → β) : Prop :=
  ∀ (z : Fin n → ℤ) (x v : Vec n), f (x + latticeVec z, v) = f (x, v)

/-- The open unit cube `(0,1)ⁿ`, a fundamental cell of `𝕋ⁿ`. -/
def unitCube : Set (Vec n) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- Lebesgue measure on `𝕋ⁿ` (total mass `|𝕋ⁿ| = 1`), realized on the unit cube. -/
abbrev torusVolume : Measure (Vec n) := volume.restrict unitCube

/-- Lebesgue measure `dx dv` on the phase space `𝕋ⁿ × ℝⁿ`. -/
abbrev phaseVolume : Measure (Vec n × Vec n) := volume.restrict (unitCube ×ˢ univ)

/-! ## The background flow and the two stationary equations -/

/-- The divergence `∇·F = ∑ᵢ ∂ᵢFᵢ` of a vector field `F : ℝⁿ → ℝⁿ`. -/
def divergence (F : Vec n → Vec n) (x : Vec n) : ℝ :=
  ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i

/-- The acceleration `c = (D_x b) b` of the background flow along its trajectories. -/
def acceleration (b : Vec n → Vec n) (x : Vec n) : Vec n := fderiv ℝ b x (b x)

/-- The corrected drift `F = b − ε c`. -/
def correctedDrift (b : Vec n → Vec n) (ε : ℝ) (x : Vec n) : Vec n :=
  b x - ε • acceleration b x

/-- The standard Gaussian `M(y) = (2π)^{-n/2} e^{-|y|²/2}`. -/
def maxwellian (y : Vec n) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)

/-- The local Maxwellian `M_b(x, v) = M(v − b(x))`. -/
def localMaxwellian (b : Vec n → Vec n) (p : Vec n × Vec n) : ℝ := maxwellian (p.2 - b p.1)

/-- The left-hand side of the stationary kinetic Fokker–Planck equation `eq:stationary-kfp`,
`∇ₓ·(vρ) + ε⁻¹ ∇ᵥ·((b − v)ρ) − ε⁻¹ Δᵥρ`, at `(x, v)`. -/
def stationaryKFPOperator (b : Vec n → Vec n) (ε : ℝ) (ρ : Vec n × Vec n → ℝ) (x v : Vec n) :
    ℝ :=
  divergence (fun x' => ρ (x', v) • v) x
    + ε⁻¹ * divergence (fun v' => ρ (x, v') • (b x - v')) v
    - ε⁻¹ * Δ (fun v' => ρ (x, v')) v

/-- The left-hand side of the stationary corrected approximation `eq:stationary-approx`,
`∇ₓ·(Fu) − εΔₓu`, at `x`. -/
def stationaryCorrectedOperator (b : Vec n → Vec n) (ε : ℝ) (u : Vec n → ℝ) (x : Vec n) : ℝ :=
  divergence (fun x' => u x' • correctedDrift b ε x') x - ε * Δ u x

/-- `ρ` is a normalized stationary kinetic density: a smooth function on `𝕋ⁿ × ℝⁿ` that solves
`eq:stationary-kfp` and has total mass one. -/
def IsKineticStationaryDensity (b : Vec n → Vec n) (ε : ℝ) (ρ : Vec n × Vec n → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ IsPeriodicInPosition ρ ∧ (∀ x v, stationaryKFPOperator b ε ρ x v = 0) ∧
    ∫ p, ρ p ∂phaseVolume = 1

/-- `u` is a normalized stationary density of the acceleration corrected approximation: a
smooth function on `𝕋ⁿ` that solves `eq:stationary-approx` and has total mass one. -/
def IsCorrectedStationaryDensity (b : Vec n → Vec n) (ε : ℝ) (u : Vec n → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ IsPeriodic u ∧ (∀ x, stationaryCorrectedOperator b ε u x = 0) ∧
    ∫ x, u x ∂torusVolume = 1

/-! ## The weighted class `𝒮_M` of Definition `def:SM` -/

/-- The Gaussian measure `M(y) dx dy` on `𝕋ⁿ × ℝⁿ`; `𝓗 = L²` of this measure. -/
abbrev gaussianPhaseMeasure : Measure (Vec n × Vec n) :=
  phaseVolume.withDensity fun p => ENNReal.ofReal (maxwellian p.2)

/-- The class `𝒮_M` (Definition `def:SM`): smooth functions `f(x, y)` on `𝕋ⁿ × ℝⁿ` such that
`(1 + |y|)^N ∂ₓ^α ∂_y^β f ∈ 𝓗` for every `N` and all multi-indices `α, β`. The mixed partial
derivatives of total order `k` are controlled by the norm of the `k`-th Fréchet derivative. -/
def MemSM (f : Vec n × Vec n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ IsPeriodicInPosition f ∧
    ∀ N k : ℕ, MemLp (fun p => (1 + ‖p.2‖) ^ N * ‖iteratedFDeriv ℝ k f p‖) 2 gaussianPhaseMeasure

/-- The centered profile `φ(x, y) = ρ(x, b(x) + y) / M(y)` of `eq:approx-1`. -/
def centeredProfile (b : Vec n → Vec n) (ρ : Vec n × Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  ρ (p.1, b p.1 + p.2) / maxwellian p.2

/-! ## Norms and velocity moments -/

/-- The measure `M_b(x, v)⁻¹ dx dv` on `𝕋ⁿ × ℝⁿ`. -/
abbrev inverseMaxwellianMeasure (b : Vec n → Vec n) : Measure (Vec n × Vec n) :=
  phaseVolume.withDensity fun p => ENNReal.ofReal ((localMaxwellian b p)⁻¹)

/-- The Gaussian-weighted norm `‖Ψ‖_{L²(M_b⁻¹)} = (∫∫ |Ψ|² / M_b dx dv)^{1/2}`. -/
def weightedL2Norm (b : Vec n → Vec n) (Ψ : Vec n × Vec n → ℝ) : ℝ≥0∞ :=
  eLpNorm Ψ 2 (inverseMaxwellianMeasure b)

/-- The spatial marginal `m(x) = ∫ ρ(x, v) dv`. -/
def marginal (ρ : Vec n × Vec n → ℝ) (x : Vec n) : ℝ := ∫ v, ρ (x, v)

/-- The flux, the first velocity moment `∫ v ρ(x, v) dv`. -/
def flux (ρ : Vec n × Vec n → ℝ) (x : Vec n) : Vec n := ∫ v, ρ (x, v) • v

/-- The `L²(𝕋ⁿ)` norm. -/
def torusL2Norm {F : Type*} [NormedAddCommGroup F] (f : Vec n → F) : ℝ≥0∞ :=
  eLpNorm f 2 torusVolume

/-- The `H¹(𝕋ⁿ)` norm `(‖w‖²_{L²} + ‖∇w‖²_{L²})^{1/2}` of `w` with gradient `Dw`. -/
def h1Norm (w : Vec n → ℝ) (Dw : Vec n → Vec n) : ℝ≥0∞ :=
  (torusL2Norm w ^ 2 + torusL2Norm Dw ^ 2) ^ (1 / 2 : ℝ)

/-! ## `H¹(𝕋ⁿ)`, first integrals, the selected limit and transport correctors -/

/-- `Dw` is the weak gradient of `w` on `ℝⁿ`. -/
def HasWeakGradient (w : Vec n → ℝ) (Dw : Vec n → Vec n) : Prop :=
  ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, w x • ∇ φ x = -∫ x, φ x • Dw x

/-- `w ∈ H¹(𝕋ⁿ)` with weak gradient `Dw`: both are `ℤⁿ`-periodic and square integrable on the
cell, and `Dw` is the weak gradient of `w` on `ℝⁿ`. -/
def IsPeriodicH1With (w : Vec n → ℝ) (Dw : Vec n → Vec n) : Prop :=
  IsPeriodic w ∧ IsPeriodic Dw ∧ MemLp w 2 torusVolume ∧ MemLp Dw 2 torusVolume ∧
    HasWeakGradient w Dw

/-- `φ` belongs to the space `𝓘_b` of Sobolev first integrals (`eq:first-integral-space`):
`φ ∈ H¹(𝕋ⁿ)` and `b·∇φ = 0` almost everywhere. -/
def IsFirstIntegral (b : Vec n → Vec n) (φ : Vec n → ℝ) (Dφ : Vec n → Vec n) : Prop :=
  IsPeriodicH1With φ Dφ ∧ ∀ᵐ x, ⟪b x, Dφ x⟫ = 0

/-- `u₀ ∈ 𝓘_b` solves the normalized variational problem `eq:selected-limit-variational`:
`∫ u₀ = 1` and `∫ (∇u₀ + c u₀)·∇φ = 0` for every `φ ∈ 𝓘_b`. -/
def IsSelectedLimit (b : Vec n → Vec n) (u₀ : Vec n → ℝ) (Du₀ : Vec n → Vec n) : Prop :=
  IsFirstIntegral b u₀ Du₀ ∧ ∫ x, u₀ x ∂torusVolume = 1 ∧
    ∀ φ Dφ, IsFirstIntegral b φ Dφ →
      ∫ x, ⟪Du₀ x + u₀ x • acceleration b x, Dφ x⟫ ∂torusVolume = 0

/-- `χ` solves the transport corrector equation `b·∇χ = Gu₀` (`eq:limit-transport-corrector`) in
`H⁻¹(𝕋ⁿ)`, with the weak operators of `eq:weak-operators`:
`−∫ χ b·∇φ = −∫ (∇u₀ + c u₀)·∇φ` for every `φ ∈ H¹(𝕋ⁿ)`. -/
def IsTransportCorrector (b : Vec n → Vec n) (u₀ : Vec n → ℝ) (Du₀ : Vec n → Vec n)
    (χ : Vec n → ℝ) : Prop :=
  ∀ φ Dφ, IsPeriodicH1With φ Dφ →
    -∫ x, χ x * ⟪b x, Dφ x⟫ ∂torusVolume =
      -∫ x, ⟪Du₀ x + u₀ x • acceleration b x, Dφ x⟫ ∂torusVolume

end StationaryKFP
