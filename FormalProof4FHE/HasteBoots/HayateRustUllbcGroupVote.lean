module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathArgs

@[expose] public section
/-!
# The successful worker's Merkle call returns true before drop and exit
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupVote

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued)
open HayateRustUllbcGroupLayout.Layout (digests)
open HayateRustUllbcGroupDigests (sliced sliced_image collected)
open HayateRustUllbcGroupPathBound (validated image checked)
open HayateRustUllbcGroupPathArgs
open HayateRustUllbcPathResult (unchanged)
open HayateRustUllbcExit (drop)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
/-- In the successful worker, the actual read-only child receives
    the proof of the selected group and returns true. -/
theorem checked_path (loaded : l.Loaded base) (im : Mirror base mem)
    (ran : block (handler lib cleanup fuel depth) cleanup worker checkPath
      (validated mem l k ds) s = some r) (next : later worker r.pc r.heap) :
    r.pc = some 21 ∧ r.heap (.localSlot 29) = .bits 1 ∧
    r.receipt = some ⟨checking mem l k ds,pathRequest l k ds,⟨.bits 1,[]⟩⟩ ∧
    ∃ n post, depth = n+1 ∧ Frame lib cleanup fuel n multiPath.id s (checking mem l k ds)
      (l.shift.merkle k ds.length) post ⟨.bits 1,[]⟩ r.state := by
  obtain ⟨cur,dest,body,called,last⟩ := completed ran
  rw [choosing loaded im] at body
  cases body
  have term : checkPath.exit = .call pathCall 21 15 := rfl
  rw [term,call] at called
  obtain ⟨pc,dst⟩ := Prod.mk.inj (Option.some.inj last)
  rw [← dst,← pc] at next
  have site : primary (siteHooks worker checkPath.number) = some ⟨2,0,38⟩ := rfl
  have entry : target worker ⟨2,0,38⟩ = .body multiPath.id := rfl
  obtain ⟨req,after,n,post,changed,ans,args,ret⟩ :=
    at_site top (source_mem (i := worker) (j := 19) rfl) term site entry called
  rw [sent] at args
  cases args
  have vote : dest (.localSlot 29) = .bits 1 := next
  have valid := vote
  rw [assigned (d := 29) (by rfl) ret.assigned] at valid
  have no := HayateRustUllbcPathResult.returned (.inl rfl) ret.frame.returned
  obtain ⟨val,ops⟩ := ans
  cases valid
  cases no
  rw [← dst]
  exact ⟨pc.symm,vote,ret.record,n,post,ret.lower,ret.frame⟩
theorem accepted_path (vote : mem (.localSlot 29) = .bits 1)
    (ran : block h cleanup worker testPath mem s = some r) :
    r.pc = some 22 := by
  rw [← overwrite vote] at ran
  cases ran
  rfl

theorem dropping (ran : block h cleanup worker finish mem s = some r) :
    r.pc = some 24 := by
  obtain ⟨_,_,_,_,last⟩ := completed ran
  have term : finish.exit = .drop (.slot 13 4687) 1129 24 7 := rfl
  rw [term,leave] at last
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
  exact (Prod.mk.inj (Option.some.inj eq)).1.symm

theorem stopped (ran : block h cleanup worker done mem s = some r) :
    r.pc = none := by
  obtain ⟨_,_,_,_,last⟩ := completed ran
  rw [show done.exit = .ret from rfl,leave] at last
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
  exact (Prod.mk.inj (Option.some.inj eq)).1.symm
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupVote
