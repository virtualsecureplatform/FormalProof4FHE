module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardArguments

@[expose] public section
/-!
# Recover both nested slice reborrows directly from hash_table_block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardBorrows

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
theorem lift (held : Held base mem tableBlock.id (args mode p idx size q len))
    (run : AtCall tableBlock.id 1 mem req after) :
    req.values = liftArgs (address push p) idx (address push q) len ∧
    Mirror base after := by
  let bb := raw tableBlock.id 1
  let m := ((bb.body.take 5).foldlM step (table mem p idx q len)).getD mem
  have head : (bb.body.take 5).foldlM step mem = some m := by
    conv => lhs; rw [← installed held]
    rfl
  have borrow := reborrow (mem := m) (dst := 9) (dest := 19109) (ty := 18838)
    (inner := 2201) (word := 827) (src := 5)
    (show m (.localSlot 5) = .pointer (address push q) (some len) from rfl)
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  have eq : bb.body = bb.body.take 5 ++ bb.body.drop 5 := rfl
  change bb.body.foldlM step mem = _ at ran
  rw [eq,List.foldlM_append,head] at ran
  change (step m (.assign (.slot 9 19109) (.ref .shared (.deref (.slot 5 18838) 2201)
      (.copy (.metadata (.slot 5 18838) 827))))).bind _ = _ at ran
  rw [borrow] at ran
  cases ran
  cases e
  cases packed
  refine ⟨rfl,?_⟩
  intro root
  refine Eq.trans ?_ (held.image root)
  cases root <;> rfl
theorem base_block (held : Held base mem tableBlock.id (args mode p idx size q len))
    (run : AtCall tableBlock.id 5 mem req after) :
    req.values = blockArgs (address push p) 0 idx (address push q) len ∧
    Mirror base after := by
  let bb := raw tableBlock.id 5
  let m := ((bb.body.take 6).foldlM step (table mem p idx q len)).getD mem
  have head : (bb.body.take 6).foldlM step mem = some m := by
    conv => lhs; rw [← installed held]
    rfl
  have borrow := reborrow (mem := m) (dst := 14) (dest := 19182) (ty := 18838)
    (inner := 2201) (word := 827) (src := 5)
    (show m (.localSlot 5) = .pointer (address push q) (some len) from rfl)
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := run
  have eq : bb.body = bb.body.take 6 ++ bb.body.drop 6 := rfl
  change bb.body.foldlM step mem = _ at ran
  rw [eq,List.foldlM_append,head] at ran
  change (step m (.assign (.slot 14 19182) (.ref .shared (.deref (.slot 5 18838) 2201)
      (.copy (.metadata (.slot 5 18838) 827))))).bind _ = _ at ran
  rw [borrow] at ran
  cases ran
  cases e
  cases packed
  refine ⟨rfl,?_⟩
  intro root
  refine Eq.trans ?_ (held.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardBorrows
