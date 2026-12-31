module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindFrame

@[expose] public section
/-!
# The singleton plain binder copies the tree through a relocated reference
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindBypass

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

open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)

def place := Place.deref (.slot 2 58674) 1221
def copyRoot := Step.assign (.slot 0 1221) (.use (.copy place) true)

theorem copied (frame : Inputs base mem a b idx size)
    (tree : b.load base = some (digest z)) :
    let m := replace mem (.localSlot 8) .vacant
    step m copyRoot = some (replace m (.localSlot 0) (digest z)) := by
  let m := replace mem (.localSlot 8) .vacant
  have seen : Mirror base m := by
    intro q
    refine Eq.trans ?_ (frame.im q)
    cases q <;> rfl
  have at₂ : m (.localSlot 2) = .pointer (address push b) none := frame.two
  have addr : HayateRustUllbcHeap.address m place = some (address push b) := by
    rw [← overwrite at₂]
    rfl
  have rd : HayateRustUllbcHeap.read m place = some (digest z) := by
    rw [HayateRustUllbcHeap.read,addr]
    change (address push b).load m = _
    rw [seen.load,tree]
    exact congrArg some (relocated push z)
  change step m copyRoot = _
  rw [copyRoot,step,assign,evaluate,take,operand,rd]
  rfl

theorem returned (work : Work base mem a b idx size 147 (some 3))
    (tree : b.load base = some (digest z))
    (ran : block h cleanup 147 (raw 147 3) mem s = some r) :
    idx = 0 ∧ size = 1 ∧ r.pc = none ∧ r.heap (.localSlot 0) = digest z := by
  obtain ⟨frame,stage⟩ := work
  cases stage with
  | skip _ edge => rcases edge with eq|eq <;> contradiction
  | single _ one zero =>
    obtain ⟨cur,out,body,called,go⟩ := completed ran
    let m := replace mem (.localSlot 8) .vacant
    let ds := [7,5,4,3,2,1,20,19].map Step.dead
    change (step m copyRoot >>= fun u => ds.foldlM step u) = some cur at body
    rw [copied frame tree] at body
    cases body
    have eq := (Prod.mk.inj (Option.some.inj called)).1
    subst out
    obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
    rw [← pc₀,← mem₀]
    exact ⟨zero,one,rfl,rfl⟩

/-- The identity branch has the same reply ABI as the hashed branch.
    It need not return a value previously observed at a SHAKE call. -/
theorem exported (ret : post (.localSlot 0) = digest z) :
    HayateRustUllbcWriteback.reply 147 mem xs post = some ⟨digest z,[]⟩ := by
  rw [HayateRustUllbcWriteback.reply_iff,ret]
  refine ⟨?_,.nil⟩
  change (digest z).present = some (value push (digest z))
  rw [relocated]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindBypass
