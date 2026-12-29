module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardColumns

@[expose] public section
/-!
# Recover base and extension tuple labels, round casts and borrowed slices
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardBlocks

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuards (keeps)
open HayateRustUllbcSeparate (preserved)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (ready preserves unchanged at_method)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt call block Next)
open HayateRustUllbcExit (checked Dispose leave)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll)
open HayateRustUllbcForwardSites
open HayateRustUllbcForwardTransfer (checked_sites)
open HayateRustUllbcHeap (Address Root)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcRelocate (push address value)
open HayateRustUllbcStore (replace)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcExit (branch)
open HayateRustUllbcBranchReads (Agrees read_slot)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCall (Service Request prepare)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcForwardFrames (raw plain Held args branches)
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustMir (Register)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcEval (unsigned)
open HayateRustUllbcForwardArguments (AtCall table installed liftArgs blockArgs)
open HayateRustUllbcRelocate (map_eq)
open HayateRustUllbcForwardColumns (Tagged to64 to32)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u g z : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {h : Handler S} {ref job : SiteRef} {ph : Phase}
    {how : Poll} {op : Instruction} {name : String}
variable {base init cur : Heap} {xs : List Datum} {p q : Address} {mode size idx len : Nat}
    {v : Datum} {lib : Service} {seg : Segment} {req : Request} {writes : List Write}
variable {last : Heap} {reg tags : Register} {e : End}
variable {round : Nat} {self : Datum} {fields : List Datum}
theorem base_block (held : Held base mem helper111.id (blockArgs p round idx q len))
    (rlt : round < 2^64) (lt : idx < 2^64) (run : AtCall helper111.id 0 mem req after) :
    Tagged req.values after [87,72,66,49]
      (blockArgs (address push p) (round % 2^32) idx (address push q) len) ∧
    Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  rw [held.direct (by decide)] at ran
  cases ran
  cases e
  cases packed
  refine ⟨⟨.root (.localSlot 7),.root (.localSlot 14),rfl,?_,rfl⟩,?_⟩
  · unfold blockArgs
    conv => rhs; rw [← to64 lt,← to32 rlt]
    rfl
  intro root
  refine Eq.trans ?_ (mirror helper111.id base (blockArgs p round idx q len) root)
  cases root <;> rfl
theorem extension (held : Held base mem extensionHash.id (blockArgs p round idx q len))
    (rlt : round < 2^64) (lt : idx < 2^64) (run : AtCall extensionHash.id 0 mem req after) :
    Tagged req.values after [87,72,69,49]
      (blockArgs (address push p) (round % 2^32) idx (address push q) len) ∧
    Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  rw [held.direct (by decide)] at ran
  cases ran
  cases e
  cases packed
  refine ⟨⟨.root (.localSlot 7),.root (.localSlot 14),rfl,?_,rfl⟩,?_⟩
  · unfold blockArgs
    conv => rhs; rw [← to64 lt,← to32 rlt]
    rfl
  intro root
  refine Eq.trans ?_ (mirror extensionHash.id base (blockArgs p round idx q len) root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardBlocks
