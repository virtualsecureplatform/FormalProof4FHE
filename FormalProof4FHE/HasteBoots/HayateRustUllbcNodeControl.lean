module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeSites

@[expose] public section
/-!
# Connect all four projected register checks to successful Rust branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeControl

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
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
open HayateRustUllbcNodeSteps (next dst moves Ran called shape)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcHashState (message)
open HayateRustUllbcNodeFields (Args Pair Started Encoded Updated assigned afterMoves Recorded)
open HayateRustUllbcNodeHeader (Checked headerBlocks toBlock assembled address₆)
open HayateRustUllbcNodeFields (created converted)
open HayateRustUllbcDigestAdapters (as_ref moved_bytes)
open HayateRustUllbcNodeAbsorb (pair_after absorb)
open HayateRustUllbcNodeChildren (Borrowed left_view left_update right_view right_update)
open HayateRustUllbcNodeResult (reset drop_hash result)
open HayateRustUllbcNodeHeader (start progress)
open HayateRustUllbcNodeAbsorb (first)
open HayateRustUllbcNodeFields (entered)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcFixedSites (external)
open HayateRustUllbcNodeExecution (Frame marked Advanced)
open HayateRustUllbcReceipt (atState)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcNodeSites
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
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
variable {q : Args} {init : Heap}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
theorem checks (hit : bb ∈ (sourceBody method).blocks) :
    noTrailer (siteHooks method bb.number) = true ∧
    reflects (watch bb.number (instructions method bb).length) bb.exit = true ∧
    during bb.number 0 = entering (some bb.number) ∧
    watch bb.number 0 = none ∧
    (∀ pc ∈ targets bb.exit,
      entering pc = during bb.number (instructions method bb).length) ∧
    ∀ k op, (instructions method bb)[k]? = some op → siteOK bb k op = true := by
  have cert := List.all_eq_true.mp verified bb hit
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at cert
  refine ⟨cert.1.1.1.1.1,cert.1.1.1.1.2,cert.1.1.1.2,cert.1.1.2,cert.1.2,?_⟩
  intro k op pos
  have h := cert.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h

theorem instruction (hit : source method bb.number = some bb)
    (pos : (instructions method bb)[k]? = some op) : siteOK bb k op = true :=
  (checks (source_mem hit)).2.2.2.2.2 k op pos

theorem no_trailer (hit : source method bb.number = some bb)
    (here : siteHooks method bb.number = .trailer ref) : False := by
  have off := (checks (source_mem hit)).1
  rw [here] at off
  contradiction

theorem start (hit : source method bb.number = some bb) (reg : Register) :
    during bb.number 0 = entering (some bb.number) ∧ Guard reg bb.number 0 := by
  obtain ⟨_,_,st,off,_⟩ := checks (source_mem hit)
  exact ⟨st,fun _ _ h => by rw [off] at h; contradiction⟩

theorem finish (hit : source method bb.number = some bb)
    (ran : block h cleanup method bb mem s = some r) :
    entering r.pc = during bb.number (instructions method bb).length := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  exact (checks (source_mem hit)).2.2.2.2.1 _ (destination go)
theorem branch (hit : source method bb.number = some bb)
    (go : leave cleanup (checked method) mem bb.exit = some (pc,out))
    (guard : Guard reg bb.number (instructions method bb).length) :
    Agrees method mem reg tags bb.exit := by
  have shape := (checks (source_mem hit)).2.1
  generalize endEq : bb.exit = term at shape go ⊢
  cases term <;> try trivial
  case check test expected why j' k' =>
    intro d n direct val
    have got := HayateRustUllbcBranchReads.read_slot direct
      (HayateRustUllbcExit.asserted go).2
    cases Datum.bits.inj (val.symm.trans got)
    rw [reflects,direct,Option.map_some,Bool.and_eq_true,beq_iff_eq] at shape
    exact guard _ _ shape.1
  intro bad
  contradiction

theorem observed_at (hit : source method bb.number = some bb)
    (pos : (instructions method bb)[k]? = some (.visit ref)) :
    Observed bb.number k ref ∧ (∀ n, target method ref ≠ .body n) ∧
      (bb.number = 17 → (phases method bb)[k]? = some ph → ph.action = .emit) := by
  have h := instruction hit pos
  simp only [siteOK,HayateRustUllbcNodeSites.observed,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro n eq
    have ext := h.1.2
    rw [external,eq] at ext
    contradiction
  intro last phase
  have e := h.2
  simp only [last,phase,bne_self_eq_false,Bool.false_or,Option.any_some] at e
  unfold emit at e
  split at e <;> first | contradiction | assumption
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeControl
