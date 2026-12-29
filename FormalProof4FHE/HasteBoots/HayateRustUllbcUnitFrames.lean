module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupBound

@[expose] public section
/-!
# Relate the callback call site to the input images and exact Rust unit reply
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUnitFrames

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open HayateRustUllbcCallbackFrame
open HayateRustUllbcStackReturn (Returned at_site result)
open HayateRustUllbcExit (leave)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcCallbackOperands (verify term prepared visible moved values)
open HayateRustUllbcWriteback (reply_iff paths Updates)
open HayateRustUllbcStore (root_eq)
open HayateRustUllbcCallbackChild (forwarded forwarded_call)
open HayateRustUllbcTableInput (Input)
open HayateRustUllbcTableFrames (callbacks)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcCallbackChild (finish)
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcCall (Service)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcCallbackBank (group)
open HayateRustUllbcCallPrefix (before_call)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
variable {cur : Heap}
variable {h : Handler S} {changed last : Heap}
variable {p : Local} {env : Handler S} {orders : Order S}
variable {bb : BasicBlock} {ph : Phase} {srv : Service} {pc : Option Nat}
/-- These three methods return the same Result type and have no
    exported mutable parameters. -/
abbrev IsUnit (i : Nat) := i = tableCallback.id ∨ i = tablePaths.id ∨ i = tableWorker.id
/-- Every return from the second block preserves the exact payload
    installed in the return place by verify_table_group. -/
theorem after_call (done : run h cleanup tableCallback.id gas (some 0) init s = some (out,t))
    (ran : block h cleanup tableCallback.id invokeBlock init s = some r) :
    r.heap (.localSlot 0) = out (.localSlot 0) := by
  obtain _|gas := gas
  · contradiction
  obtain ⟨bb,next,hit,move,later⟩ := HayateRustUllbcDriver.split done
  cases positions.1.symm.trans hit
  cases Option.some.inj (move.symm.trans ran)
  obtain ⟨_,_,_,_,exit⟩ := completed ran
  rw [term,leave] at exit
  have pc : r.pc = some 2 := (Prod.mk.inj (Option.some.inj exit)).1.symm
  rw [pc] at later
  exact (finish later).1

theorem forwarded_values (bound : Bound mem xs host)
    (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs)
    (present : bb = invokeBlock)
    (phase : (phases tableCallback.id bb)[21]? = some ph)
    (prior : ((phases tableCallback.id bb).take 21).foldlM (tick srv)
      (enter tableCallback.id host (args k)) = some cur)
    (op : bb.exit = .call inv j u)
    (sent : prepare (clear cur ph.dead) inv = some (req,after)) :
    req.values = forwarded xs k ∧ Mirror host after := by
  subst bb
  cases term.symm.trans op
  have pos : (instructions tableCallback.id invokeBlock)[21]? =
      some (.invoke group 0 .result none) := rfl
  have head := HayateRustUllbcReport.head (ref := group) (source_mem positions.1)
    term phase pos rfl
  have body := before_call phase pos head prior
  obtain ⟨a,b,len,x,y,rfl,_,_,_,_,installed⟩ := fixed bound arity word
  exact visible installed body sent
theorem exported (unit : IsUnit i) (result : post (.localSlot 0) = accepted.value) :
    HayateRustUllbcWriteback.reply i mem xs post = some accepted := by
  have none : paths i = [] := by rcases unit with rfl|rfl|rfl <;> decide +kernel
  rw [reply_iff,result,none]
  exact ⟨rfl,HayateRustUllbcWriteback.updates_iff.mp rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUnitFrames
