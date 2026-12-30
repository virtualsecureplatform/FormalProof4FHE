import FormalProof4FHE.LWE.GSWOneCircularLiftBudgetBound

/-! # Reusable correctness and both games under one short LWE bound -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftWork
open scoped FormalProof4FHE
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView
open GSWQuadraticPreimageGSW (StoredAdversary)
open Switch.Slice.Partial.Graph.Gates.Unread (loss)
open FiniteBlock (bias)
open PublicChallenge (levels)
open LiftGates (bill)
open LiftBlock (Ordinary slack)
open LiftBudget (Short)
open FiniteWork (Check)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)

variable {w ρ d t z b : ℕ} {ε : ℝ}

/-- Four additional bits of margin cover the sum in the stored game,
which makes two comparisons to the uniform law. -/
theorem errors (hc : Check k d b (z+4)) (hs : Short k w ρ (z+4)) :
    loss k + slack k w ρ ≤ 1 / 2^z ∧
    loss k + 2*slack k w ρ ≤ 1 / 2^z := by
  have he := LiftBudget.extra k hc.positive hc.statistics hs
  have ht := ConcreteBudget.small k hc.statistics
  have hp : 0 ≤ loss k := by unfold loss; positivity
  have hh : (1:ℝ)/2^z = 16*(1/2^(z+4):ℝ) := by
    rw [pow_add]
    ring
  rw [hh]
  constructor <;> linarith only [he,ht,hp,show 0 ≤ (1/2^(z+4):ℝ) by positivity]

theorem local_le : bill w b ≤ bill w (2*b+3) := by
  unfold bill
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

theorem indCPA (hc : Check k d b (z+4)) (hs : Short k w ρ (z+4))
    (ht : bill w (2*b+3) ≤ t) (hl : Ordinary d (M+C) w ρ t ε)
    (A : Attack) (ha : TwoStage.Bounded k A b) : bias k (fresh k) A ≤ ε + 1 / 2^z := by
  have h := LiftGame.indCPA k (LiftBudget.fits k hc.positive hs) (ε := ε)
    (fun f hf ↦ hl f (hf.budget ht)) hc.block A ha
  exact h.trans (by linarith only [(errors k hc hs).1])

theorem stored (hc : Check k d b (z+4)) (hs : Short k w ρ (z+4))
    (ht : bill w b ≤ t) (hl : Ordinary d (M+C) w ρ t ε)
    (F : offer) (hf : Mixture S F b) : advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z := by
  have h := LiftGame.stored k (LiftBudget.fits k hc.positive hs) (ε := ε)
    (fun f hg ↦ hl f (hg.budget ht))
    (FiniteWork.fits k hc.block) (FiniteWork.smaller k hc.block) F hf
  exact h.trans (by linarith only [(errors k hc hs).2])

/-- One check of the binary LWE premise suffices for both security
games. Correctness itself only uses the large-modulus conditions. -/
theorem family (hc : Check k d b (z+4)) (hs : Short k w ρ (z+4))
    (ht : bill w (2*b+3) ≤ t) (hl : Ordinary d (M+C) w ρ t ε) :
    Operational.Correct k (fresh k) ∧
    (∀ A : Attack, TwoStage.Bounded k A b → bias k (fresh k) A ≤ ε + 1 / 2^z) ∧
    (∀ F : offer, Mixture S F b → advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z) :=
  ⟨FiniteWork.correct k hc,indCPA k hc hs ht hl,stored k hc hs (local_le.trans ht) hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftWork
