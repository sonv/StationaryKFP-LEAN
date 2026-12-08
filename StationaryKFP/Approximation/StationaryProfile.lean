/-
Copyright (c) 2026 Yoichiro Mori, Chanoknun Sintavanuruk, Truong-Son Van. All rights reserved.
-/
module

public import StationaryKFP.Approximation.TransportOperator

/-!
# The first-order profile and the exact residual

Three objects that §3 of `main-ndim-projection.tex` (commit `1f1676f`) builds from a smooth
spatial density `a`, where `c = (D_x b) b` is the acceleration and `g[a]` the kinetic corrector:
- the diffusion operator `G a = ∇ₓ·(∇ₓ a + c a)` in strong form. The source defines `G` weakly in
  §1, `⟨G w, φ⟩ = −∫ (∇ₓ w + c w)·∇ₓ φ dx` (`eq:weak-operators`, l.663–671). For a smooth `a` this
  is the smooth function `Δₓ a + ∇ₓ·(c a)`, which the graph node `sec:approximation#residual`
  records;
- the first-order profile `a + ε g[a]`, whose spatial density is `a` and whose flux is `eq:Q-flux`
  (l.1367–1374). For `a = u_ε` it is `f_∞^ε = u_ε + ε g[u_ε]` (graph node
  `sec:approximation#first-order-profile`, l.1380–1386);
- the exact residual `G a + 𝒯 g[a]`. For `a = u_ε` it is `R_u^ε = G u_ε + 𝒯 g[u_ε]` (graph node
  `sec:approximation#residual`, l.1532–1536).

These are internal definitions, not part of the frozen surface. They are written for every
density `a`; the source uses them for the smooth stationary density `u_ε`. As for a smooth
density at l.1312, the corrector takes the gradient `∇ₓ a` of the density.
-/

@[expose] public section

open scoped Gradient

noncomputable section

namespace StationaryKFP

variable {n : ℕ}

/-- The diffusion operator `G a = ∇ₓ·(∇ₓ a + c a)` of `eq:weak-operators` (l.663–671), in strong
form, for a smooth spatial density `a`; here `c = (D_x b) b` is the acceleration. For a smooth `a`
it equals `Δₓ a + ∇ₓ·(c a)`, and integration by parts gives the weak form
`⟨G a, φ⟩ = −∫ (∇ₓ a + c a)·∇ₓ φ dx`. -/
def diffusionOperator (b : Vec n → Vec n) (a : Vec n → ℝ) (x : Vec n) : ℝ :=
  divergence (fun x' => ∇ a x' + a x' • acceleration b x') x

/-- The first-order profile `a + ε g[a]` in centered variables `(x, y)`, where `g[a]` is the
kinetic corrector of the density `a` with its gradient `∇ₓ a`. For the stationary density
`a = u_ε` it is `f_∞^ε = u_ε + ε g[u_ε]` (l.1380–1386). -/
def firstOrderProfile (b : Vec n → Vec n) (ε : ℝ) (a : Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  a p.1 + ε * kineticCorrector b a (∇ a) p

/-- The exact residual `G a + 𝒯 g[a]` in centered variables `(x, y)`, where `G` is the diffusion
operator and `𝒯` the transport operator. For the stationary density `a = u_ε` it is the residual
`R_u^ε = G u_ε + 𝒯 g[u_ε]` of l.1532–1536. -/
def stationaryResidual (b : Vec n → Vec n) (a : Vec n → ℝ) (p : Vec n × Vec n) : ℝ :=
  diffusionOperator b a p.1 + transportOperator b (kineticCorrector b a (∇ a)) p

end StationaryKFP
