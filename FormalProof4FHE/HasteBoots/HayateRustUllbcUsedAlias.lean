module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedRows

@[expose] public section
/-!
# Checking both row slices and discharging the inconsistent-source exit
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedAlias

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
variable {idx : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

open HayateRustUllbcUsedState
open HayateRustUllbcUsedReject (Accept)

open HayateRustUllbcRootLoads (less less_eq)

theorem bounds (st : Stored f x base) (fr : Alias x base mem n e m)
    (val : mem (.localSlot 51) = .pointer (x.component m) (some as₀.length))
    (lhs : x.rows[m]? = some as₀)
    (ran : block h cleanup (method f) (raw (method f) 46) mem s = some r) :
    Advanced f x base n 46 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have steps : (raw (method f) 46).body.foldlM step mem =
      (step mem (.assign (.slot 50 24035) (.ref .shared (.deref (.slot 51 42413) 2201) (.copy (.metadata (.slot 51 42413) 827))))
        >>= ((raw (method f) 46).body.drop 1).foldlM step) := by cases f <;> rfl
  rw [steps,reborrow val,← overwrite fr.number,← overwrite fr.vals] at body
  have flag : cur (.localSlot 63) = .bits (less n x.rows.length) := by
    cases f <;> cases body <;> rfl
  rw [less_eq (lt_trans (bound fr.row) st.sources.fits) st.count] at flag
  rw [← overwrite flag] at go
  by_cases lt : n < x.rows.length
  · rw [decide_eq_true lt] at go
    cases r
    cases f <;> cases go <;> cases body <;>
      refine ⟨rfl,.thisRow ⟨⟨⟨?_,fr.src,fr.used,rfl⟩,fr.seen,fr.prev,fr.checked,
        fr.iter,fr.row,rfl,fr.elem,fr.active,fr.pass⟩,fr.matchRoot⟩ rfl lhs lt rfl⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rw [decide_eq_false lt] at go
  cases f <;> cases go

theorem check (st : Stored f x base) (fr : Alias x base mem n e m)
    (val : mem (.localSlot 58) = .pointer (x.component n) (some bs.length))
    (lhs : x.rows[m]? = some as₀) (rhs : x.rows[n]? = some bs)
    (old : mem (.localSlot 50) = .pointer (x.component m) (some as₀.length))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 49 mem s r) :
    Advanced f x base n 49 r := by
  let left := Datum.pointer (x.component m) (some as₀.length)
  let right := Datum.pointer (x.component n) (some bs.length)
  let after := edit (replace mem (.localSlot 50) left)
    [(57,right),(59,.vacant),(50,.vacant),(57,.vacant)]
  have im : Mirror base after := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have steps : (raw (method f) 49).body =
      [.assign (.slot 57 24037) (.ref .shared (.deref (.slot 58 51710) 2201) (.copy (.metadata (.slot 58 51710) 827))),.dead 59] := by cases f <;> rfl
  have args : moves (method f) 49 mem = some (request (method f) 49 [left,right],after) := by
    rw [moves,steps,List.foldlM_cons,reborrow val]
    conv => lhs; rw [← overwrite old]
    cases f <;> rfl
  have get := HayateRustUllbcUsedLoads.compared st im lhs rhs
  have resp : response codec p read s (method f) 49 after [left,right] =
      some (⟨bit (decide (as₀.map canonical = bs.map canonical)),[]⟩,s) := by
    have h₀ := congrArg (Option.map fun y => (y,s)) get
    cases f <;> exact h₀
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args resp
    (changed := after) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,.answer ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked,
    fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩,fr.matchRoot⟩ rfl lhs rhs⟩
  all_goals
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

theorem same (safe : SafeDrop cleanup) (fr : Alias x base mem n e m)
    (val : mem (.localSlot 49) = bit (decide (as₀.map canonical = bs.map canonical)))
    (lhs : x.rows[m]? = some as₀) (rhs : x.rows[n]? = some bs)
    (ran : block h cleanup (method f) (raw (method f) 50) mem s = some r)
    (ok : Valid x ∨ Accept f h cleanup r.pc r.heap r.state) :
    Advanced f x base n 50 r := by
  by_cases eq : as₀.map canonical = bs.map canonical
  · have checked : Checked x n := by
      refine ⟨e,true,fr.row,fr.active,fun _ => ⟨fr.pass,?_⟩⟩
      intro j hit
      cases hit.symm.trans fr.matchRoot
      exact ⟨_,_,lhs,rhs,eq⟩
    have seen : mem (.localSlot 4) = bits (x.reps (n+1)) := by
      rw [found fr.active fr.matchRoot,fr.seen]
    rw [decide_eq_true eq] at val
    rw [← overwrite val] at ran
    cases f <;> cases ran <;> refine ⟨rfl,.good ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,
      seen,fr.prev,extend fr.checked checked⟩,fr.iter,bound fr.row⟩ checked⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rcases ok with all|tail
  · obtain ⟨a,b,h₁,h₂,h⟩ := (checked_valid all fr.row fr.active).2 m fr.matchRoot
    cases lhs.symm.trans h₁
    cases rhs.symm.trans h₂
    exact (eq h).elim
  rw [decide_eq_false eq] at val
  rw [← overwrite val] at ran
  exfalso
  cases f <;> cases ran <;> exact HayateRustUllbcUsedReject.inconsistent safe tail

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedAlias
