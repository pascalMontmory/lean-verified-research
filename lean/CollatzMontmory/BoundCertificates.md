# CollatzMontmory/BoundCertificates — source et preuves en Markdown

[Source Lean](BoundCertificates.lean) · [Formules et portée](../../docs/collatz-montmory.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `c7ebfc899ff74a174c7d642a84806a2b093a87bf12f1ba2ff50d48a1a11bf2b6`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `CollatzMontmory.below89_certificate`
- `CollatzMontmory.below89_firstHit`
- `CollatzMontmory.bound89_sharp`
- `CollatzMontmory.bound89_transfer`
- `CollatzMontmory.reachesWithin_iff`

## Portée enregistrée

Ordinary Lean-kernel evaluation verifies that every start 1..89 reaches 1 in at most 73 half-step T iterations; start 73 attains that bound. An orbit entering \<=89 at time k reaches 1 by k+73. The assertion that all starts enter \<=89 is not assumed or proved.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import CollatzMontmory.BoundChange

/-! Kernel-evaluated finite certificates. These are exact checks of the stated
finite sets, never an extrapolation to all starting integers. -/
namespace CollatzMontmory
open TwinTransfer

def reachesWithin (B n : ℕ) : ℕ → Bool
  | 0 => decide (n ≤ B)
  | h+1 => decide (n ≤ B) || reachesWithin B (collatzStep n) h

theorem reachesWithin_iff (B n h : ℕ) : reachesWithin B n h = true ↔
    ∃ t ≤ h, (collatzStep^[t]) n ≤ B := by
  induction h generalizing n with
  | zero => simp [reachesWithin]
  | succ h ih =>
    simp only [reachesWithin,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (hn | ⟨t,ht,hit⟩)
      · exact ⟨0,by omega,hn⟩
      · exact ⟨t+1,by omega,by simpa [Function.iterate_succ_apply] using hit⟩
    · rintro ⟨t,ht,hit⟩
      cases t with
      | zero => exact Or.inl hit
      | succ t => exact Or.inr ⟨t,by omega,by simpa [Function.iterate_succ_apply] using hit⟩

set_option maxRecDepth 8192 in
theorem below89_certificate :
    ∀ n : Fin 89, reachesWithin 1 (n.val+1) 73 = true := by decide

theorem below89_firstHit (n : ℕ) (hn : 1 ≤ n) (hB : n ≤ 89) :
    ∃ t ≤ 73, firstHit 1 n t := by
  let i : Fin 89 := ⟨n-1,by omega⟩
  have he : i.val+1 = n := by dsimp [i]; omega
  have h := below89_certificate i
  rw [he,reachesWithin_iff] at h
  obtain ⟨k,hk,hreach⟩ := h
  obtain ⟨t,ht,hfirst⟩ := firstHit_of_reachable hreach
  exact ⟨t,le_trans ht hk,hfirst⟩

set_option maxRecDepth 8192 in
theorem bound89_sharp : firstHit 1 73 73 := by
  constructor
  · decide
  · have h : ∀ s : Fin 73, 1 < (collatzStep^[s.val]) 73 := by decide
    intro s hs
    exact h ⟨s,hs⟩

theorem bound89_transfer {n k : ℕ} (hn : 0 < n) (hk : firstHit 89 n k) :
    ∃ t ≤ k+73, firstHit 1 n t := by
  have he := firstHit_entrance_bounds hn hk
  obtain ⟨l,hl,hfirst⟩ := below89_firstHit _ he.1 he.2
  exact ⟨k+l,by omega,firstHit_concat (by decide) hk hfirst⟩

end CollatzMontmory
````
