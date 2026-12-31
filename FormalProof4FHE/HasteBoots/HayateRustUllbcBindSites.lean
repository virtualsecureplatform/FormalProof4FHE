module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardTransfer
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSteps

@[expose] public section
/-!
# Control flow of the three root binders, including the plain identity branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindSites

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
open HayateRustUllbcForwardSites (sends slotZero emit)
def family : List Nat := [146,147,160]
def Selected (i : Nat) := i ∈ family

theorem cases_of (sel : Selected i) : i = 146 ∨ i = 147 ∨ i = 160 := by
  simpa only [Selected,family,List.mem_cons,List.not_mem_nil,or_false] using sel

theorem unchecked (sel : Selected i) : checked i = false := by
  rcases cases_of sel with rfl|rfl|rfl <;> rfl

def Planned (i j k : Nat) (ref : SiteRef) (z : Nat) :=
  (i = 146 ∧ j = 0 ∧ k = 13 ∧ ref = ⟨1,0,0⟩ ∧ z = 160) ∨
  (i = 147 ∧ j = 7 ∧ k = 11 ∧ ref = ⟨1,0,14⟩ ∧ z = 161) ∨
  (i = 160 ∧ j = 7 ∧ k = 7 ∧ ref = ⟨1,0,14⟩ ∧ z = 168) ∨
  (i = 160 ∧ j = 8 ∧ k = 11 ∧ ref = ⟨2,0,16⟩ ∧ z = 169)

def short (i : Nat) (pc : Option Nat) := i == 147 && pc == some 3
def warm (i : Nat) (pc : Option Nat) := ready i pc && !short i pc

def Marker (i : Nat) (ref : SiteRef) :=
  (i = 146 ∧ ref = ⟨2,0,4⟩) ∨ (i = 147 ∧ (ref = ⟨2,0,6⟩ ∨ ref = ⟨2,0,18⟩)) ∨
  (i = 160 ∧ ref = ⟨3,0,34⟩)
local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def accepts (i j k : Nat) (ref : SiteRef) (z : Nat) : Bool :=
  @decide (Planned i j k ref z) (by unfold Planned; infer_instance)
def site (i : Nat) (bb : BasicBlock) (k : Nat) : Instruction → Bool
  | .put .. => sends i bb (k+1) == sends i bb k
  | .visit ref =>
    match target i ref with
    | .body z =>
      accepts i bb.number k ref z && HayateRustUllbcDigestReturns.methods.contains z && slotZero bb.exit &&
      forwardsDigest i ref.letter && !sends i bb k && sends i bb (k+1)
    | .foreign name =>
      name == "mir::return" && sends i bb k && sends i bb (k+1) &&
      ((phases i bb)[k]?).any emit && @decide (Marker i ref) (by unfold Marker; infer_instance)
  | _ => false

def valid (i : Nat) (bb : BasicBlock) :=
  let ops := instructions i bb
  noTrailer (siteHooks i bb.number) &&
    sends i bb 0 == ready i (some bb.number) &&
    (!warm i (some bb.number) || bb.body.all (keeps 0) && preserves bb.exit) &&
    ((targets bb.exit).all fun pc => warm i pc == sends i bb ops.length) &&
    ((List.range ops.length).all fun k => (ops[k]?).all (site i bb k))

theorem verified :
    family.all (fun i => (sourceBody i).blocks.all (valid i)) = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindSites
