module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Receivers
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafTests

@[expose] public section
/-!
# Check the control and return sites of the table and parameter digest forwarding routines
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardSites

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuards (keeps)
open HayateRustUllbcSeparate (preserved)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (methods ready preserves unchanged at_method)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt call block Next)
open HayateRustUllbcExit (checked Dispose leave)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u g z : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {h : Handler S} {ref job : SiteRef} {ph : Phase}
    {how : Poll} {op : Instruction} {name : String}
def family : List Nat := [174,138,166,148,168,169,123,133]
def Selected (i : Nat) := i ∈ family

theorem cases_of (sel : Selected i) : i = 174 ∨ i = 138 ∨ i = 166 ∨ i = 148 ∨ i = 168 ∨ i = 169 ∨
    i = 123 ∨ i = 133 := by
  simpa only [Selected,family,List.mem_cons,List.not_mem_nil,or_false] using sel

theorem digest (sel : Selected i) : i ∈ HayateRustUllbcDigestReturns.methods := by
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem unchecked (sel : Selected i) : checked i = false := by
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The table branches, single-call wrappers and both context builders, including
    their actual instruction offsets after removal of StorageDead. -/
def Planned (i j k : Nat) (ref : SiteRef) (z : Nat) :=
  (i = 174 ∧ j = 1 ∧ k = 6 ∧ ref = ⟨1,0,2⟩ ∧ z = 138) ∨
  (i = 174 ∧ j = 5 ∧ k = 6 ∧ ref = ⟨2,0,10⟩ ∧ z = 166) ∨
  (i = 174 ∧ j = 6 ∧ k = 18 ∧ ref = ⟨3,0,12⟩ ∧ z = 152) ∨
  (i = 138 ∧ j = 0 ∧ k = 19 ∧ ref = ⟨1,0,0⟩ ∧ z = 152) ∨
  (i = 166 ∧ j = 0 ∧ k = 23 ∧ ref = ⟨1,0,0⟩ ∧ z = 171) ∨
  (i = 148 ∧ j = 0 ∧ k = 23 ∧ ref = ⟨1,0,0⟩ ∧ z = 162) ∨
  (i = 168 ∧ j = 0 ∧ k = 7 ∧ ref = ⟨1,0,0⟩ ∧ z = 172) ∨
  (i = 169 ∧ j = 0 ∧ k = 7 ∧ ref = ⟨1,0,0⟩ ∧ z = 161) ∨
  (i = 123 ∧ j = 4 ∧ k = 5 ∧ ref = ⟨1,0,8⟩ ∧ z = 142) ∨
  (i = 133 ∧ j = 2 ∧ k = 9 ∧ ref = ⟨1,0,4⟩ ∧ z = 150)

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def accepts (i j k : Nat) (ref : SiteRef) (z : Nat) : Bool :=
  @decide (Planned i j k ref z) (by unfold Planned; infer_instance)
def sends (i : Nat) (bb : BasicBlock) (k : Nat) : Bool :=
  ready i (some bb.number) || match bb.exit with
    | .call inv .. => inv.dest.direct == some 0 && (instructions i bb).length < k + 2
    | _ => false

def slotZero : End → Bool
  | .call inv .. => inv.dest.direct == some 0
  | _ => false

def emit (ph : Phase) :=
  match ph.action with
  | .emit => true
  | _ => false

def site (i : Nat) (bb : BasicBlock) (k : Nat) : Instruction → Bool
  | .put .. => sends i bb (k+1) == sends i bb k
  | .visit ref =>
    match target i ref with
    | .body z =>
      accepts i bb.number k ref z && HayateRustUllbcDigestReturns.methods.contains z && slotZero bb.exit &&
      forwardsDigest i ref.letter && !sends i bb k && sends i bb (k+1)
    | .foreign name =>
      name == "mir::return" && sends i bb k && sends i bb (k+1) &&
      ((phases i bb)[k]?).any emit
  | _ => false

def valid (i : Nat) (bb : BasicBlock) :=
  let ops := instructions i bb
  noTrailer (siteHooks i bb.number) &&
    sends i bb 0 == ready i (some bb.number) &&
    (!ready i (some bb.number) || bb.body.all (keeps 0) && preserves bb.exit) &&
    ((targets bb.exit).all fun pc => ready i pc == sends i bb ops.length) &&
    ((List.range ops.length).all fun k => (ops[k]?).all (site i bb k))

theorem verified :
    family.all (fun i => (sourceBody i).blocks.all (valid i)) = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardSites
