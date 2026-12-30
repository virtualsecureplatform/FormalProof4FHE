module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafExecution

@[expose] public section
/-!
# Read each live tag and length from its exact assignment
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafWords

open HayateRustSource
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcPhases (instructions phases)
open HayateRustUllbcConditions (source)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCall (Service)
open HayateRustUllbcDriver (Next)
open HayateRustUllbcCapture (Write collect)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcExit (Dispose leave asserted)
open HayateRustUllbcGuardTail (reading)
open HayateRustUllbcSlotEffects (instruction)
open HayateRustUllbcLeafSlots (method)
open HayateRustUllbcLeafLayout (raw Layout)
open HayateRustUllbcLeafRoute (Row observed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {bb : BasicBlock} {j k d : Nat} {S : Type} {lib : Service}
    {base mem post last out : Heap} {cleanup : Dispose} {pc : Option Nat} {xs : List Write}
    {r : Next S} {l : Layout} {rs : List Row}
theorem checked_bound
    (tail : collect lib ((phases method (raw 33)).drop 12) post = some (xs,last))
    (go : leave cleanup (HayateRustUllbcExit.checked method)
      (beforeExit method (raw 33) last) (raw 33).exit = some (pc,out)) :
    out (.localSlot 49) = post (.localSlot 49) := by
  let cmp := (raw 33).body[13]'(by decide +kernel)
  have seq : (phases method (raw 33)).drop 12 = [⟨[],.localStep cmp⟩] := rfl
  rw [seq] at tail
  obtain ⟨next,_,first,rest,_⟩ := HayateRustUllbcCapture.first tail
  cases rest
  have term : (raw 33).exit = .check (.move (.slot 50 2098)) true
      (.bounds (.move (.slot 54 827)) (.copy (.slot 53 827))) 36 22 := rfl
  rw [term] at go
  have finish : HayateRustUllbcRvalue.step post cmp = some last := first
  exact (reading (d := 49) (by decide +kernel) (asserted go).2).trans
    (instruction (by decide +kernel) finish)

/-- The helper tags are both zero on this path. Only the two bounds
    reads require a length from the query slice. -/
def wordAt (l : Layout) (j k : Nat) :=
  if j = 20 ∧ k = 6 ∨ j = 33 ∧ k = 11 then l.ids.length else 0
theorem value {rhs : HayateRustMir.Rhs} (hit : source method bb.number = some bb)
    (seen : observed base l rs bb.number mem r)
    (tail : collect lib ((phases method bb).drop (k+1)) post = some (xs,last))
    (go : leave cleanup (HayateRustUllbcExit.checked method)
      (beforeExit method bb last) bb.exit = some (pc,r.heap))
    (pos : (instructions method bb)[k]? = some (.put d rhs))
    (site : bb.number = 2 ∧ k = 0 ∨ bb.number = 20 ∧ k = 6 ∨ bb.number = 25 ∧ k = 18 ∨ bb.number = 33 ∧ k = 11) :
    tagOrBits (post (.localSlot d)) = some (wordAt l bb.number k) := by
  rcases site with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [j] at hit
    have eq : source method 2 = some (raw 2) := rfl
    cases eq.symm.trans hit
    have here : (instructions method (raw 2))[0]? = some (.put 9 .any) := rfl
    cases here.symm.trans pos
    have nil : (phases method (raw 2)).drop 1 = [] := rfl
    rw [nil] at tail
    cases tail
    have eq₁ : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [eq₁]
    rw [show r.heap (.localSlot 9) = HayateRustUllbcLeafLayout.checked.value from seen]
    rfl
  · rw [j] at hit
    have eq : source method 20 = some (raw 20) := rfl
    cases eq.symm.trans hit
    have here : (instructions method (raw 20))[6]? = some (.put 26 .any) := rfl
    cases here.symm.trans pos
    have nil : (phases method (raw 20)).drop 7 = [] := rfl
    rw [nil] at tail
    cases tail
    have eq₁ : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [eq₁]
    rw [show r.heap (.localSlot 26) = .bits l.ids.length from seen]
    rfl
  · rw [j] at hit
    have eq : source method 25 = some (raw 25) := rfl
    cases eq.symm.trans hit
    have here : (instructions method (raw 25))[18]? = some (.put 30 .any) := rfl
    cases here.symm.trans pos
    have nil : (phases method (raw 25)).drop 19 = [] := rfl
    rw [nil] at tail
    cases tail
    have eq₁ : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [eq₁]
    obtain ⟨row,ok⟩ := seen
    rw [ok]
    rfl
  · rw [j] at hit
    have eq : source method 33 = some (raw 33) := rfl
    cases eq.symm.trans hit
    have here : (instructions method (raw 33))[11]? = some (.put 49 .any) := rfl
    cases here.symm.trans pos
    have val : post (.localSlot 49) = .bits l.ids.length := (checked_bound tail go).symm.trans seen
    rw [val]
    rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafWords
