module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenExecution
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootMetadata
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootStable

@[expose] public section
/-!
# Recover the six dynamic vector and slice lengths in extension openings
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLive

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}
open HayateRustUllbcOpenStage (Pre Prefix At Advanced Reached nextIndex leaves route)
open HayateRustUllbcOpenSuccess (Accept)
open HayateRustUllbcOpenLeaf (Hashes)
open HayateRustUllbcOpenVote (Authenticated)
local notation "nextPC" => HayateRustUllbcOpenStage.target
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCapture (collect Write)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcBranchReads (Agrees)
variable {last : Heap} {reg tags : HayateRustMir.Register} {e : End} {svc : Service}
    {writes : List Write} {ph : Phase} {ps : List Phase} {rhs : HayateRustMir.Rhs}
open HayateRustUllbcRootStable (stable preserve_prefix)
open HayateRustUllbcRootMetadata (metadata load_meta)
open HayateRustUllbcOpenStage (target live)

theorem located (hit : source method bb.number = some bb) (here : bb.number ∈ route) :
    bb = raw method 0 ∨
    bb = raw method 1 ∨
    bb = raw method 4 ∨
    bb = raw method 6 ∨
    bb = raw method 8 ∨
    bb = raw method 11 ∨
    bb = raw method 13 ∨
    bb = raw method 14 ∨
    bb = raw method 16 ∨
    bb = raw method 19 ∨
    bb = raw method 20 ∨
    bb = raw method 21 ∨
    bb = raw method 22 ∨
    bb = raw method 23 ∨
    bb = raw method 24 ∨
    bb = raw method 26 ∨
    bb = raw method 28 ∨
    bb = raw method 29 ∨
    bb = raw method 31 ∨
    bb = raw method 32 ∨
    bb = raw method 34 ∨
    bb = raw method 35 ∨
    bb = raw method 36 ∨
    bb = raw method 38 ∨
    bb = raw method 39 := by
  have h := List.mem_map_of_mem (f := source method) here
  rw [hit] at h
  have eq : route.map (source method) =
      [raw method 0,
        raw method 1,
        raw method 4,
        raw method 6,
        raw method 8,
        raw method 11,
        raw method 13,
        raw method 14,
        raw method 16,
        raw method 19,
        raw method 20,
        raw method 21,
        raw method 22,
        raw method 23,
        raw method 24,
        raw method 26,
        raw method 28,
        raw method 29,
        raw method 31,
        raw method 32,
        raw method 34,
        raw method 35,
        raw method 36,
        raw method 38,
        raw method 39].map some := rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h

def watches (j k : Nat) :=
  (j = 1 ∧ k = 6) ∨
  (j = 4 ∧ k = 3) ∨
  (j = 14 ∧ k = 6) ∨
  (j = 21 ∧ k = 5) ∨
  (j = 22 ∧ k = 6) ∨
  (j = 26 ∧ k = 11)

def wordAt (x : Packet) (n j : Nat) : Nat :=
  match j with
  | 1 => x.rows.length
  | 21 => (x.rows[n]?.getD []).length
  | _ => x.ids.length

theorem value (hit : source method bb.number = some bb)
    (stage : At lib cleanup fuel x base f mem n (some bb.number))
    (next : At lib cleanup fuel x base f r.heap (nextIndex bb.number n) (target x n bb.number))
    (prior : ((phases method bb).take k).foldlM (tick svc) mem = some cur)
    (ticked : tick svc cur ph = some post)
    (phase : (phases method bb)[k]? = some ph)
    (tail : collect svc ((phases method bb).drop (k+1)) post = some (writes,last))
    (go : leave cleanup (checked method) (beforeExit method bb last) bb.exit = some (pc,r.heap))
    (pos : (instructions method bb)[k]? = some (.put d rhs))
    (loc : watches bb.number k) :
    tagOrBits (post (.localSlot d)) = some (wordAt x n bb.number) := by
  rcases loc with ⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩
  · rw [eq] at hit next
    have here : source method 1 = some (raw method 1) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 1))[6]? = some (.put 13 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 1)).drop 7 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At lib cleanup fuel x base f r.heap n (some 4) at next
    cases next with
    | rows _ sz => rw [sz]; rfl
  · rw [eq] at hit next
    have here : source method 4 = some (raw method 4) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 4))[3]? = some (.put 15 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 4)).drop 4 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At lib cleanup fuel x base f r.heap n (some 6) at next
    cases next with
    | sizes _ _ sz => rw [sz]; rfl
  · rw [eq] at hit next
    have here : source method 14 = some (raw method 14) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 14))[6]? = some (.put 24 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 14)).drop 7 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At lib cleanup fuel x base f r.heap n (some 16) at next
    cases next with
    | test _ _ sz => rw [sz]; rfl
  · rw [eq] at hit next
    have here : source method 21 = some (raw method 21) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 21))[5]? = some (.put 31 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 21)).drop 6 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At lib cleanup fuel x base f r.heap n (some 23) at next
    cases next with
    | width _ _ _ row key sz =>
      rw [sz]
      change some row.length = some (x.rows[n]?.getD []).length
      rw [key]
      rfl
  · rw [eq] at hit next
    have here : source method 22 = some (raw method 22) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 22))[6]? = some (.put 48 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 22)).drop 7 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At lib cleanup fuel x base f r.heap n (some 24) at next
    cases next with
    | total _ _ _ sz => rw [sz]; rfl
  · rw [eq] at hit stage
    have here : source method 26 = some (raw method 26) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 26))[11]? = some (.put 41 .any) := rfl
    cases op.symm.trans pos
    have get : (phases method (raw method 26))[11]? = some (metadata 6 30711 41) := rfl
    cases get.symm.trans phase
    have safe : ((phases method (raw method 26)).take 11).all (stable 6) = true := by decide +kernel
    cases stage with
    | verified fr _ _ _ _ _ =>
      rw [load_meta ((preserve_prefix safe prior).trans fr.ids) ticked]
      rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLive
