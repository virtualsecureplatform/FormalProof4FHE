module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardBorrows

@[expose] public section
/-!
# Recover WHG1 and LWH1 column tuples from the moved serializer arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardColumns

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
/-- A borrowed tuple with a borrowed domain label. Both referents
    are observable in the callee input heap even after all moves. -/
def Tagged (vals : List Datum) (after : Heap) (tag : List Nat) (fields : List Datum) :=
  ∃ t d : Address, vals = [.pointer t none] ∧
    t.load after = some (.tuple (.pointer d none :: fields)) ∧
    d.load after = some (.array (tag.map Datum.bits))

def column (p : Address) (idx : Nat) (q : Address) (len : Nat) :=
  [Datum.pointer p none,.bits idx,.pointer q (some len)]

theorem to64 (lt : idx < 2 ^ 64) :
    unsigned .u64 (unsigned .usize idx) = idx := by
  change idx % (2^64) % (2^64) = _
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem to32 (lt : round < 2 ^ 64) :
    unsigned .u32 (unsigned .usize round) = round % 2 ^ 32 := by
  change round % (2^64) % (2^32) = _
  rw [Nat.mod_eq_of_lt lt]
theorem grouped (held : Held base mem tableBlock.id (args mode p idx size q len))
    (lt : idx < 2^64) (run : AtCall tableBlock.id 6 mem req after) :
    Tagged req.values after [87,72,71,49] (column (address push p) idx (address push q) len) ∧
    Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  rw [← installed held] at ran
  cases ran
  cases e
  cases packed
  refine ⟨⟨.root (.localSlot 17),.root (.localSlot 22),rfl,?_,rfl⟩,?_⟩
  · unfold column
    conv => rhs; rw [← to64 lt]
    rfl
  intro root
  refine Eq.trans ?_ (held.image root)
  cases root <;> rfl

theorem lifted (held : Held base mem helper83.id (liftArgs p idx q len))
    (lt : idx < 2^64) (run : AtCall helper83.id 0 mem req after) :
    Tagged req.values after [76,87,72,49] (column (address push p) idx (address push q) len) ∧
    Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  rw [held.direct (by decide)] at ran
  cases ran
  cases e
  cases packed
  refine ⟨⟨.root (.localSlot 6),.root (.localSlot 11),rfl,?_,rfl⟩,?_⟩
  · unfold column
    conv => rhs; rw [← to64 lt]
    rfl
  intro root
  refine Eq.trans ?_ (mirror helper83.id base (liftArgs p idx q len) root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardColumns
