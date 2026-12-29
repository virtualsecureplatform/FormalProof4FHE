module
public import FormalProof4FHE.HasteBoots.HayateRustPrivacy
public import FormalProof4FHE.HasteBoots.HayateRustSource.Receivers

@[expose] public section
/-!
# Separate the mutable SHAKE receiver from ordinary argument evaluation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustHashReceivers

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustInstructions
open HayateRustSwitches HayateRustProjectTags HayateRustOutcomes
open HayateRustJumps HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustMachinePath
open HayateRustIsolation HayateRustReturnValues
open HayateRustPrivacy (places)
open HayateRustMarshal (Powers store)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a c d : Call α} {i : Nat} {bb : Block}
    {bank : Bank α} {model : Model α} {ref : SiteRef} {pow : Powers α} {vs : List (Value α)}
abbrev create := "pcs::utils::hash::Hash::new"
abbrev update := "pcs::utils::hash::impl::update_hash_value"
abbrev reset := "pcs::utils::hash::impl::output_reset"

def valid (t : Target) (slot : Option (Nat × Nat)) (args : List Term) : Bool :=
  match t with
  | .body _ => slot.isNone
  | .foreign n =>
    if n = create then slot.any (fun x => x.2 == 0)
    else if n = update ∨ n = reset then
      slot.any (fun x => x.2 != 0) &&
        match args with
        | .opaque :: _ => true
        | _ => false
    else slot.isNone

def check (i : Nat) := (methods i).blocks.all fun b =>
  (places b).all fun r => valid (target i r) (hashPlace i r.letter)
    ((HayateRustSource.registers i).operands r.point)

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 75000 in
private theorem finite : (List.range 183).all check = true := by decide +kernel

theorem certified (top : i < 183)
    (present : bb ∈ (methods i).blocks) (used : ref ∈ places bb) :
    valid (target i ref) (hashPlace i ref.letter)
      ((HayateRustSource.registers i).operands ref.point) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp finite i (List.mem_range.mpr top)) _ present) ref used

theorem borrowed (top : i < 183)
    (present : bb ∈ (methods i).blocks) (used : ref ∈ places bb)
    (slot : target i ref = .foreign update ∨ target i ref = .foreign reset) :
    (∃ j k, hashPlace i ref.letter = some (j,k) ∧ k ≠ 0) ∧
    firstFree (source model i a bank ref) = true := by
  have ok := certified top present used
  have h : (hashPlace i ref.letter).any (fun x => x.2 != 0) = true ∧
      (match (HayateRustSource.registers i).operands ref.point with
       | .opaque :: _ => true | _ => false) = true := by
    rcases slot with h|h <;> rw [h] at ok <;> exact Bool.and_eq_true_iff.mp ok
  constructor
  · cases eq : hashPlace i ref.letter with
    | none => rw [eq] at h; cases h.1
    | some p =>
      obtain ⟨j,k⟩ := p
      rw [eq] at h
      exact ⟨j,k,rfl,bne_iff_ne.mp h.1⟩
  · unfold source readArgs
    cases e : (HayateRustSource.registers i).operands ref.point with
    | nil => rfl
    | cons x xs => rw [e] at h; cases x <;> first | rfl | cases h.2
/-- Updates whose slices come from the node, grouped leaf or a complete
serialization. Both MIR operands are supplied at the call boundary. -/
def writers := [internalNode.id,extensionFixed.id,profileHash.id,matrixDigest.id,
  plainDigest.id,liftDigest.id,helper97.id,helper104.id,helper106.id,
  helper112.id,helper116.id,helper117.id]

def pair (xs : List HayateRustLocals.Term) :=
  match xs with
  | [.opaque,.opaque] => true
  | _ => false

def pairAt (i : Nat) (r : SiteRef) :=
  match target i r with
  | .foreign n =>
    n != update || pair ((HayateRustSource.registers i).operands r.point)
  | .body _ => true

set_option maxHeartbeats 36000000 in
theorem opaque_pair (known : i ∈ writers)
    (present : bb ∈ (methods i).blocks) (used : ref ∈ places bb)
    (isUpdate : target i ref = .foreign update) :
    HayateRustReturnValues.source model i a bank ref = [.hole,.hole] := by
  have checked : writers.all (fun j =>
      (methods j).blocks.all fun b => (places b).all (pairAt j)) = true := by decide +kernel
  have raw := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked i known) bb present) ref used
  rw [pairAt,isUpdate] at raw
  change pair ((HayateRustSource.registers i).operands ref.point) = true at raw
  rw [HayateRustReturnValues.source,readArgs]
  unfold pair at raw
  split at raw
  · rename_i eq
    rw [eq]
    rfl
  cases raw
def extensionSite (i : Nat) (r : SiteRef) :=
  match target i r with
  | .body j => j != extensionFixed.id ||
      (i == extensionHash.id && r.letter == 1 && r.point == 0)
  | .foreign _ => true

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 65000 in
private theorem extension_sites : (List.range 183).all (fun i =>
    (methods i).blocks.all fun b => (places b).all (extensionSite i)) = true := by decide +kernel

/-- The extension tuple is consumed only by the extracted block
wrapper. Its input slot in the projected call is otherwise erased. -/
theorem extension (top : i < 183)
    (present : bb ∈ (methods i).blocks) (used : ref ∈ places bb)
    (fn : target i ref = .body extensionFixed.id) :
    i = extensionHash.id ∧ ref.letter = 1 ∧ source model i a bank ref = [.hole] := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp extension_sites i (List.mem_range.mpr top)) _ present) ref used
  simp only [extensionSite,fn,bne_self_eq_false,Bool.false_or,Bool.and_eq_true_iff,
    beq_iff_eq] at hit
  obtain ⟨⟨rfl,label⟩,pos⟩ := hit
  refine ⟨rfl,label,?_⟩
  rw [source,readArgs,pos]
  rfl
/-- The new typed tuples occupy the slots left to the host by
the generic register projection. Rust Fn calls also carry a receiver. -/
def tuplePosition (i l : Nat) : Option Nat :=
  if (i = helper83.id ∨ i = helper92.id ∨ i = helper111.id) ∧ l = 1 ∨
      i = tableBlock.id ∧ l = 3 ∨ i = helper104.id ∧ l = 2 then some 0
  else if i = helper105.id ∧ (l = 1 ∨ l = 2) then some 1
  else none

def unused (i : Nat) (r : SiteRef) : Bool :=
  match tuplePosition i r.letter with
  | none => true
  | some n =>
    match ((HayateRustSource.registers i).operands r.point)[n]? with
    | some .opaque => true
    | _ => false

def formers := [helper83.id,helper92.id,helper111.id,tableBlock.id,helper104.id,helper105.id]

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 65000 in
private theorem tuple_sites : formers.all (fun i =>
    (methods i).blocks.all fun b => (places b).all (unused i)) = true := by decide +kernel

theorem tuple_slot {n : Nat}
    (present : bb ∈ (methods i).blocks) (used : ref ∈ places bb)
    (slot : tuplePosition i ref.letter = some n) :
    (source model i a bank ref)[n]? = some .hole := by
  have known : i ∈ formers := by
    unfold tuplePosition at slot
    split at slot
    · rename_i h
      rcases h with ⟨(rfl|rfl|rfl),_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    split at slot
    · rename_i h
      rw [h.1]
      decide
    cases slot
  have hit := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tuple_sites i known) _ present) _ used
  simp only [unused,slot] at hit
  have valid : ((HayateRustSource.registers i).operands ref.point)[n]? = some .opaque := by
    split at hit
    · assumption
    cases hit
  rw [source,readArgs,List.getElem?_map,List.getElem?_map,valid]
  rfl
def localSlice (i l : Nat) : Bool :=
  if i = stackDigest.id then decide (l ∈ [4,5,6])
  else i == slotDigests.id && (l == 3 || l == 4)

def erasedSlice (i : Nat) (ref : SiteRef) :=
  if localSlice i ref.letter then
    match (HayateRustSource.registers i).operands ref.point with
    | [.opaque,.opaque] => true
    | _ => false
  else true

theorem slice_clear (block : bb ∈ (methods i).blocks) (site : ref ∈ places bb)
    (used : localSlice i ref.letter = true) :
    (HayateRustReturnValues.source model i a bank ref)[1]? = some .hole := by
  have one : i = stackDigest.id ∨ i = slotDigests.id := by
    unfold localSlice at used
    split at used
    · exact .inl (by assumption)
    exact .inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp used).1)
  have cert : (methods i).blocks.all (fun b => (places b).all (erasedSlice i)) = true := by
    rcases one with rfl|rfl <;> decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp cert _ block) _ site
  rw [erasedSlice,ite_eq_left used] at ok
  have eq : (HayateRustSource.registers i).operands ref.point = [.opaque,.opaque] := by
    split at ok
    · assumption
    cases ok
  unfold HayateRustReturnValues.source HayateRustAssignments.readArgs
  rw [eq]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustHashReceivers
