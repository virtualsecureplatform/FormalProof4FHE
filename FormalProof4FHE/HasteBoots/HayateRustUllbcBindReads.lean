module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindChoice

@[expose] public section
/-!
# Relate both captured comparison registers to the actual unsigned tests
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindReads

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcBindSites (Selected short warm)
open HayateRustUllbcForwardSites (sends)
open HayateRustUllbcContextFrame (afterMoves)
variable {idx size : Nat} {v₁ v₂ : Datum}
open HayateRustUllbcBindFrame (args plainTag liftTag groupTag Inputs Stage Work equal equal_eq)

open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcPhases (phases instructions)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcCapture (collect Write)
open HayateRustUllbcForwardFrames (plain)
open HayateRustUllbcBindSites (family unchecked)
open HayateRustUllbcDigestReturns (ready)
variable {last : Heap} {reg tags : HayateRustMir.Register} {e : End} {svc : Service}
    {writes : List Write}

theorem initial (sel : Selected i) : ready i (some 0) = false := by
  rcases HayateRustUllbcBindSites.cases_of sel with rfl|rfl|rfl <;> rfl

theorem quiet (sel : Selected i) (ok : plain e = true) : Agrees i mem reg tags e := by
  cases e <;> try trivial
  intro bad
  rw [unchecked sel] at bad
  contradiction

def test (i : Nat) (bb : BasicBlock) :=
  ((i == 147 || i == 160) && (bb.number == 0 || bb.number == 1) &&
    !sends i bb (instructions i bb).length) || plain bb.exit

theorem gates : family.all (fun i => (sourceBody i).blocks.all (test i)) = true :=
  by decide +kernel

theorem tests (sel : Selected i) (hit : source i bb.number = some bb) :
    ((i = 147 ∨ i = 160) ∧ (bb = raw i 0 ∨ bb = raw i 1) ∧
      sends i bb (instructions i bb).length = false) ∨ plain bb.exit = true := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp gates i sel) bb (source_mem hit)
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at cert
  refine cert.imp_left ?_
  rintro ⟨⟨which,num⟩,fail⟩
  have eq {n : Nat} (e : bb.number = n) : bb = raw i n := by rw [e] at hit; rw [raw,hit]; rfl
  exact ⟨which,num.imp eq eq,fail⟩

theorem after_call (sel : Selected i) (hit : source i bb.number = some bb)
    (sent : sends i bb (instructions i bb).length = true) :
    Agrees i mem reg tags bb.exit :=
  quiet sel ((tests sel hit).resolve_left (fun h => by rw [h.2.2] at sent; contradiction))

theorem read147_0 (frame : Inputs base mem a b idx size)
    (ran : collect svc (phases 147 (raw 147 0)) mem = some (writes,last)) :
    beforeExit 147 (raw 147 0) last (.localSlot 5) = .bits (equal size 1) := by
  rw [← overwrite frame.four] at ran
  have h := congrArg (fun z => z.map fun u =>
    beforeExit 147 (raw 147 0) u.2 (.localSlot 5)) ran
  exact (Option.some.inj h).symm

theorem read147_1 (frame : Inputs base mem a b idx size)
    (ran : collect svc (phases 147 (raw 147 1)) mem = some (writes,last)) :
    beforeExit 147 (raw 147 1) last (.localSlot 7) = .bits (equal idx 0) := by
  rw [← overwrite frame.three] at ran
  have h := congrArg (fun z => z.map fun u =>
    beforeExit 147 (raw 147 1) u.2 (.localSlot 7)) ran
  exact (Option.some.inj h).symm

theorem read160_0 (frame : Inputs base mem a b idx size)
    (ran : collect svc (phases 160 (raw 160 0)) mem = some (writes,last)) :
    beforeExit 160 (raw 160 0) last (.localSlot 7) = .bits (equal size 1) := by
  rw [← overwrite frame.four] at ran
  have h := congrArg (fun z => z.map fun u =>
    beforeExit 160 (raw 160 0) u.2 (.localSlot 7)) ran
  exact (Option.some.inj h).symm

theorem read160_1 (frame : Inputs base mem a b idx size)
    (ran : collect svc (phases 160 (raw 160 1)) mem = some (writes,last)) :
    beforeExit 160 (raw 160 1) last (.localSlot 9) = .bits (equal idx 0) := by
  rw [← overwrite frame.three] at ran
  have h := congrArg (fun z => z.map fun u =>
    beforeExit 160 (raw 160 1) u.2 (.localSlot 9)) ran
  exact (Option.some.inj h).symm

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindReads
