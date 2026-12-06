import Lake
open Lake DSL

package «collatz-terras» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «CollatzTerras» where

@[default_target]
lean_lib Challenge where

@[default_target]
lean_lib Solution where
