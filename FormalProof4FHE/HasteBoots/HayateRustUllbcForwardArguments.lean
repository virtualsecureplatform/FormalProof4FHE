module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardControl

@[expose] public section
/-!
# Relate monitored private calls to the actual Rust statements and moves
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardArguments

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
/-- The complete Rust statement prefix and all moves in the final
    call, with the very same heap at the intermediate boundary. -/
def AtCall (i j : Nat) (mem : Heap) (req : Request) (after : Heap) :=
  ∃ cur inv l u, (raw i j).body.foldlM step mem = some cur ∧
    (raw i j).exit = .call inv l u ∧ prepare cur inv = some (req,after)

theorem at_call (top : i < count) (hit : source i bb.number = some bb)
    (phase : (phases i bb)[k]? = some ph) (pos : (instructions i bb)[k]? = some (.visit ref))
    (prior : ((phases i bb).take k).foldlM (tick lib) mem = some cur)
    (body : target i ref = .body z)
    (term : ∃ l u, bb.exit = .call inv l u ∧ pc = some l)
    (moved : prepare (clear cur ph.dead) inv = some (req,after)) :
    AtCall i bb.number mem req after := by
  obtain ⟨_,head⟩ := HayateRustUllbcPrivateEvent.head top (source_mem hit) phase pos rfl body
  obtain ⟨_,_,e,_⟩ := term
  have eq : raw i bb.number = bb := by rw [raw,hit]; rfl
  unfold AtCall
  rw [eq]
  exact ⟨_,_,_,_,HayateRustUllbcCallPrefix.before_call phase pos head prior,e,moved⟩

def table (mem : Heap) (p : Address) (idx : Nat) (q : Address) (len : Nat) :=
  edit mem [(2,.pointer (address push p) none),(3,.bits idx),
    (5,.pointer (address push q) (some len))]

theorem installed (held : Held base mem tableBlock.id (args mode p idx size q len)) :
    table mem p idx q len = mem := by
  have a : mem (.localSlot 2) = .pointer (address push p) none := held.two
  have b : mem (.localSlot 3) = .bits idx := held.three
  have c : mem (.localSlot 5) = .pointer (address push q) (some len) := held.five
  change replace (replace (replace mem _ _) _ _) _ _ = _
  rw [overwrite a,overwrite b,overwrite c]

def liftArgs (p : Address) (idx : Nat) (q : Address) (len : Nat) :=
  [Datum.pointer p none,.bits idx,.pointer q (some len)]

def blockArgs (p : Address) (round idx : Nat) (q : Address) (len : Nat) :=
  [Datum.pointer p none,.bits round,.bits idx,.pointer q (some len)]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardArguments
