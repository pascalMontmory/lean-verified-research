import Lake
open Lake DSL

package «lean-verified-research» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "b5eba595428809e96f3ed113bc7ba776c5f801ac"

@[default_target]
lean_lib JanusAudit where

@[default_target]
lean_lib SchwarzschildHilbert where

@[default_target]
lean_lib EnincaMath where

@[default_target]
lean_lib EnincaFinance where

@[default_target]
lean_lib EnincaVortex where

@[default_target]
lean_lib OpenContributions where

@[default_target]
lean_lib Montmory where

@[default_target]
lean_lib SpectralTransfer where

@[default_target]
lean_lib Complexity where

@[default_target]
lean_lib Exact where

@[default_target]
lean_lib Transfer where

@[default_target]
lean_lib PRNG where

@[default_target]
lean_lib CollatzMontmory where

@[default_target]
lean_lib ECDLP where
