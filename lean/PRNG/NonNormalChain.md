# PRNG/NonNormalChain — source et preuves en Markdown

[Source Lean](NonNormalChain.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `5b086b9dc0ecae89ba1a3d037a790abad9128bdfb87633a9964dcaf2c57493cb`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.NonNormalChain.average_preserved`
- `PRNG.NonNormalChain.centered_two_steps`
- `PRNG.NonNormalChain.firstBit_centered`
- `PRNG.NonNormalChain.one_step_nonzero`
- `PRNG.NonNormalChain.two_steps_average`
- `PRNG.NonNormalChain.zero_factor_bound_false`

## Portée enregistrée

Four-state shift-and-fair-bit transition operator: two steps equal uniform averaging, while a centered observable is nonzero after one step. No separate spectral theorem is imported.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! TACM 2.0 T6. Exact operator for (a,b) -> (b,fair bit).
Two steps erase a centered observable, while one step need not contract it
to zero. Eigenvalues alone must not be substituted for an operator norm. -/
namespace PRNG.NonNormalChain

def State := Bool × Bool
noncomputable def transition (f : State → ℝ) (s : State) : ℝ :=
  (f (s.2, false) + f (s.2, true))/2
noncomputable def average (f : State → ℝ) : ℝ :=
  (f (false,false)+f (false,true)+f (true,false)+f (true,true))/4
def firstBit (s : State) : ℝ := if s.1 then -1 else 1

theorem two_steps_average (f : State → ℝ) (s : State) :
    transition (transition f) s = average f := by
  unfold transition average
  ring

theorem average_preserved (f : State → ℝ) : average (transition f) = average f := by
  unfold average transition
  ring

theorem centered_two_steps (f : State → ℝ) (hf : average f = 0) (s : State) :
    transition (transition f) s = 0 := by rw [two_steps_average, hf]

theorem firstBit_centered : average firstBit = 0 := by norm_num [average, firstBit]

theorem one_step_nonzero : transition firstBit (false,false) = 1 := by
  norm_num [transition, firstBit]

theorem zero_factor_bound_false : ¬ |transition firstBit (false,false)| ≤ 0 * (1:ℝ) := by
  rw [one_step_nonzero]
  norm_num

end PRNG.NonNormalChain
````
