module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardBlocks

@[expose] public section
/-!
# Recover the inner tuple and its relocated borrows in both Fn adapters
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardAdapters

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
def fnArgs (self : Datum) (fields : List Datum) :=
  [self,.tuple [.tuple fields]]

def Borrowed (vals : List Datum) (after : Heap) (fields : List Datum) :=
  ∃ t : Address, vals = [.pointer t none] ∧ t.load after = some (.tuple fields)
theorem single (held : Held base mem helper113.id (fnArgs self fields))
    (run : AtCall helper113.id 0 mem req after) :
    Borrowed req.values after (fields.map (value push)) ∧ Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  rw [held.direct (by decide)] at ran
  cases ran
  cases e
  cases packed
  refine ⟨⟨.root (.localSlot 3),rfl,?_⟩,?_⟩
  · rw [← map_eq]; rfl
  intro root
  refine Eq.trans ?_ (mirror helper113.id base (fnArgs self fields) root)
  cases root <;> rfl
theorem group (held : Held base mem helper114.id (fnArgs self fields))
    (run : AtCall helper114.id 0 mem req after) :
    Borrowed req.values after (fields.map (value push)) ∧ Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  rw [held.direct (by decide)] at ran
  cases ran
  cases e
  cases packed
  refine ⟨⟨.root (.localSlot 3),rfl,?_⟩,?_⟩
  · rw [← map_eq]; rfl
  intro root
  refine Eq.trans ?_ (mirror helper114.id base (fnArgs self fields) root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardAdapters
