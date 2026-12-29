module
public import FormalProof4FHE.HasteBoots.HayateRustHashReceivers

@[expose] public section
/-!
# Locate the remaining arithmetic operands of vector challenges
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDrawSites

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustReturnValues
open HayateRustPrivacy (places)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a : Call α} {i l : Nat} {bb : Block}
    {bank : Bank α} {model : Model α} {ref : SiteRef}
inductive Kind where
  | taus | equality | independent | firstRound | reduce | callback

def Kind.index : Kind → Nat
  | .reduce | .callback => 1
  | _ => 2

def callers := [taus.id,helper39.id,helper54.id,zeroRounds.id,knownLoop.id,
  rotationLoop.id,extractLoop.id]

/-- Recover the count, reduced shape and gate tuple arguments erased by
the generic MIR projection. Fixed operands still use the ordinary rules. -/
def operand (i l : Nat) : Option Kind :=
  if i ∈ callers then
    if i = taus.id ∧ (l = 1 ∨ l = 2) then some .taus
    else if i = helper39.id ∧ l = 1 then some .equality
    else if i = helper39.id ∧ l = 2 then some .independent
    else if i = helper54.id ∧ (l = 5 ∨ l = 6) then some .firstRound
    else if i = zeroRounds.id ∧ l = 5 then some .reduce
    else if (i = knownLoop.id ∨ i = rotationLoop.id ∨ i = extractLoop.id) ∧ l = 1 then some .callback
    else none
  else none
def available (i : Nat) (r : SiteRef) :=
  match operand i r.letter with
  | none => true
  | some k =>
    match ((HayateRustSource.registers i).operands r.point)[k.index]? with
    | some .opaque => true
    | _ => false

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 65000 in
private theorem checked : callers.all (fun i =>
    (methods i).blocks.all fun b => (places b).all (available i)) = true := by decide +kernel

theorem known {k : Kind} (pos : operand i l = some k) : i ∈ callers := by
  by_cases h : i ∈ callers
  · exact h
  rw [operand,ite_eq_right h] at pos
  cases pos

theorem free {k : Kind} (present : bb ∈ (methods i).blocks) (used : ref ∈ places bb)
    (pos : operand i ref.letter = some k) :
    (source model i a bank ref)[k.index]? = some .hole := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked i (known pos)) _ present) _ used
  simp only [available,pos] at hit
  have valid : ((HayateRustSource.registers i).operands ref.point)[k.index]? = some .opaque := by
    split at hit
    · assumption
    cases hit
  rw [source,readArgs,List.getElem?_map,List.getElem?_map,valid]
  rfl

theorem distinct {k : Kind} (pos : operand i l = some k) :
    i ∉ HayateRustHashReceivers.writers ∧ i ≠ extensionHash.id ∧
    HayateRustHashReceivers.tuplePosition i l = none := by
  have mem := known pos
  simp only [callers,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨by decide,by decide,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustDrawSites
