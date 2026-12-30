module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedVector

@[expose] public section
/-!
# Preserve the argument and the SHAKE history across Rust drops
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedDestructors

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
def vacant (mem : Heap) (d : Nat) := replace mem (.localSlot d) .vacant

theorem dropped {ty id : Nat} (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r)
    (term : (raw i j).exit = .drop (.slot d ty) id k u)
    (body : (raw i j).body.foldlM step mem = some cur) (slot : cur (.localSlot d) = v) :
    r.pc = some k ∧ ∃ changes, cleanup id (vacant cur d) v = some changes ∧
      effects (vacant cur d) [v] changes = some r.heap := by
  obtain ⟨head,out,stem,invoke₀,go⟩ := completed ran
  cases Option.some.inj (body.symm.trans stem)
  rw [term] at invoke₀
  change some (cur,s,none) = some (out,r.state,r.receipt) at invoke₀
  cases (Prod.mk.inj (Option.some.inj invoke₀)).1
  rw [term,leave] at go
  obtain ⟨after,drop₀,eq⟩ := Option.bind_eq_some_iff.mp go
  have same := Prod.mk.inj (Option.some.inj eq)
  rw [same.2] at drop₀
  rw [HayateRustUllbcExit.drop] at drop₀
  obtain ⟨⟨x,m⟩,take,drop₀⟩ := Option.bind_eq_some_iff.mp drop₀
  rw [HayateRustUllbcMove.take] at take
  obtain ⟨y,hit,take⟩ := Option.bind_eq_some_iff.mp take
  change (cur (.localSlot d)).present = some y at hit
  rw [slot] at hit
  cases present hit
  change some (v,vacant cur d) = some (x,m) at take
  cases take
  exact ⟨same.1.symm,Option.bind_eq_some_iff.mp drop₀⟩

def stackDead (mem : Heap) :=
  edit mem [(16,.vacant),(15,.vacant),(18,.vacant),(17,.vacant),(14,.vacant),(13,.vacant)]

def vectorDead (mem : Heap) :=
  edit mem [(30,.vacant),(29,.vacant),(33,.vacant),(31,.vacant),(28,.vacant)]
theorem fallback (sel : Selected i) (h : Written base a buf mem none data)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 10 mem s r) :
    Advanced base a buf read i 10 r := by
  have term : (raw i 10).exit = .drop (.slot 6 77468) 3038 13 3 := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have body : (raw i 10).body.foldlM step mem = some mem := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨pc,_,_,eff⟩ := dropped ran term body h.six
  have safe := result_owned none
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.retry ⟨⟨safe.retains eff (h.vis.write _ _),(safe.keeps eff 1).trans h.one⟩,
    (safe.keeps eff 3).trans h.three,(safe.keeps eff 4).trans h.four⟩ h.got

theorem free_result (sel : Selected i) (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake msg)
    (six : mem (.localSlot 6) = lengthResult (some n))
    (ran : Ran codec eval p orders read env cleanup fuel depth i 15 mem s r) :
    Advanced base a buf read i 15 r := by
  have term : (raw i 15).exit = .drop (.slot 6 77468) 3038 17 3 := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have body : (raw i 15).body.foldlM step mem = some (stackDead mem) := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨pc,_,_,eff⟩ := dropped ran term body (v := lengthResult (some n)) six
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.freed got (((result_owned _).keeps eff 3).trans three)

theorem free_vector (sel : Selected i) (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake msg)
    (vec : mem (.localSlot 22) = .vector (encode msg))
    (ran : Ran codec eval p orders read env cleanup fuel depth i 24 mem s r) :
    Advanced base a buf read i 24 r := by
  have term : (raw i 24).exit = .drop (.slot 22 6361) 255 25 3 := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have body : (raw i 24).body.foldlM step mem = some (vectorDead mem) := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨pc,_,_,eff⟩ := dropped ran term body (v := .vector (encode msg)) vec
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.released got (((vector_owned _).keeps eff 3).trans three)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedDestructors
