module
public import FormalProof4FHE.HasteBoots.HayateRustHashReceivers
public import FormalProof4FHE.HasteBoots.HayateRustPaths

@[expose] public section
/-!
# Check which update installs the SHAKE domain prefix on every path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustHashOrder

open HayateRustFlow HayateRustSource HayateRustCalls
open HayateRustPaths (marks letters)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i : Nat} {es : List (Event α)}
/-- Only four kinds of method continue a hash after its initial input.
The local numbers below are proof hints, checked against every edge. -/
def state (i pc : Nat) : Option Nat :=
  if i = stackDigest.id ∧ 17 ≤ pc ∧ pc ≤ 23 then some 11
  else if i = slotDigests.id ∧ 15 ≤ pc ∧ pc ≤ 19 then some 14
  else if i = internalNode.id ∧ 12 ≤ pc ∧ pc ≤ 15 then some 5
  else if i = proofOfWork.id ∧ 12 ≤ pc ∧ pc ≤ 16 then some 19
  else none

def first (i l : Nat) : Bool :=
  if i = stackDigest.id ∨ i = proofOfWork.id then l == 3
  else if i = slotDigests.id ∨ i = internalNode.id then l == 2
  else i ∈ HayateRustPaths.fixedIds ∨ i = profileHash.id ∨
    i = matrixDigest.id ∨ i = helper104.id
def permit (i l : Nat) (before after : Option Nat) : Bool :=
  match ((library i).sites l).target with
  | .body _ => after.isNone
  | .foreign n =>
    if n = HayateRustHashReceivers.update then
      (hashPlace i l).any fun p =>
        (first i l || before == some p.1) && (after.isNone || after == some p.1)
    else after.isNone

def check (i : Nat) (e : Edge) : Bool :=
  match marks e.act with
  | [] => state i e.src == state i e.dst
  | [l] => permit i l (state i e.src) (state i e.dst)
  | _ => false

def checked (i : Nat) :=
  (state i 1).isNone && (library i).code.all (check i)

set_option maxHeartbeats 75000000 in
set_option maxRecDepth 65000 in
private theorem all : (List.range 183).all checked = true := by decide +kernel

inductive Seen (i : Nat) : Option Nat → List Nat → Prop
  | nil (prev : Option Nat) : Seen i prev []
  | cons {prev next : Option Nat} {l : Nat} {ls : List Nat}
      (valid : permit i l prev next = true)
      (rest : Seen i next ls) : Seen i prev (l :: ls)
theorem walk {g : Graph} {s : Store} {pc : Nat} (p : Path g pc s es)
    (ok : g.all (check i) = true) : Seen i (state i pc) (es.map Event.letter) := by
  induction p with
  | halt => exact .nil _
  | @step e s t b x member valid _ ih =>
    have h := List.all_eq_true.mp ok _ member
    rw [List.map_append,letters]
    unfold check at h
    cases eq : marks e.act with
    | nil =>
      rw [eq] at h
      rw [beq_iff_eq.mp h]
      exact ih
    | cons l ls =>
      rw [eq] at h
      cases ls with
      | nil => exact .cons h ih
      | cons => cases h

theorem entered (top : i < 183) (h : Accepts (library i).code es) :
    Seen i none (es.map Event.letter) := by
  obtain ⟨start,ok⟩ :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr top))
  obtain ⟨_,p⟩ := h
  rw [← Option.isNone_iff_eq_none.mp start]
  exact walk p ok
end
end FormalProof4FHE.HasteBoots.HayateRustHashOrder
