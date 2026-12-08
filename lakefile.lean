import Lake
open Lake DSL

package «StationaryKFP» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

/-- The formalization of Y. Mori, C. Sintavanuruk and T.-S. Van, *Sharp stationary diffusion
approximation for Langevin dynamics in arbitrary dimension*. -/
@[default_target]
lean_lib «StationaryKFP» where
  globs := #[.andSubmodules `StationaryKFP]
  leanOptions := #[
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]
