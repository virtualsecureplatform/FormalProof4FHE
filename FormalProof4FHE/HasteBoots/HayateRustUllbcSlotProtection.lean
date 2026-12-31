module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedGuards

@[expose] public section
/-!
# Preservation of live memory across pointer-free hash cleanup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotProtection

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
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcStackedServices (span)
open HayateRustUllbcEffects (Path Change follow destination applied store_away local_unchanged)
/-- A value with no reachable pointers. -/
inductive Closed : Datum → Prop
  | bits (v : Nat) : Closed (.bits v)
  | record (id : Nat) (tag : Option Nat) (xs : List Datum)
      (fields : ∀ t ∈ xs, Closed t) : Closed (.data id tag xs)
  | array (xs : List Datum) (items : ∀ t ∈ xs, Closed t) : Closed (.array xs)

theorem Closed.target (h : Closed v) : v.target = none := by
  cases h <;> rfl

theorem Closed.present (h : Closed v) (read : v.present = some y) : Closed y := by
  cases h <;> cases read
  · exact .bits _
  · exact .record _ _ _ (by assumption)
  exact .array _ (by assumption)

theorem Closed.field {f : HayateRustUllbc.Field} (h : Closed v) (get : v.fields f = some xs) :
    ∀ t ∈ xs, Closed t := by
  cases h <;> cases f <;> try contradiction
  rw [Datum.fields] at get
  split at get <;> cases get
  assumption

theorem Closed.elements (h : Closed v) (get : v.elements = some xs) :
    ∀ t ∈ xs, Closed t := by
  cases h <;> cases get
  assumption

theorem Closed.reachable (all : ∀ t ∈ xs, Closed t) (path : Path)
    (found : follow mem xs path = some v) : Closed v := by
  induction path generalizing v with
  | arg i =>
    rw [follow] at found
    obtain ⟨t,hit,some₀⟩ := Option.bind_eq_some_iff.mp found
    exact (all t (List.mem_of_getElem? hit)).present some₀
  | field p form k ih =>
    rw [follow] at found
    obtain ⟨d,read,h⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨vs,get,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,hit,present⟩ := Option.bind_eq_some_iff.mp h
    exact ((ih read).field get t (List.mem_of_getElem? hit)).present present
  | element p k ih =>
    rw [follow] at found
    obtain ⟨d,read,h⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨vs,get,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,hit,present⟩ := Option.bind_eq_some_iff.mp h
    exact ((ih read).elements get t (List.mem_of_getElem? hit)).present present
  | deref p ih =>
    rw [follow] at found
    obtain ⟨d,read,h⟩ := Option.bind_eq_some_iff.mp found
    rw [(ih read).target] at h
    contradiction

theorem no_target (all : ∀ t ∈ xs, Closed t) (path : Path) :
    (follow mem xs path).bind Datum.target = none := by
  cases found : follow mem xs path with
  | none => rfl
  | some d => exact (Closed.reachable all path found).target

variable {changes : List Change} {root : Root}

theorem keeps_step {c : Change} (all : ∀ t ∈ xs, Closed t)
    (ok : HayateRustUllbcEffects.apply base xs mem c = some out)
    (inuse : mem root ≠ .vacant) : out root = mem root := by
  obtain ⟨a,v,where₀,wrote⟩ := applied ok
  cases c with
  | update path v =>
    rw [destination,no_target all] at where₀
    contradiction
  | allocate id v =>
    cases where₀
    apply store_away wrote
    left
    intro same
    cases same
    rw [HayateRustUllbcEffects.apply,destination] at ok
    cases live : mem (.allocation id) <;> first | exact (inuse live).elim |
      simp [live] at ok

/-- A cleanup may allocate, but only into previously vacant cells. -/
theorem keeps_run (all : ∀ t ∈ xs, Closed t)
    (ok : changes.foldlM (HayateRustUllbcEffects.apply base xs) mem = some out)
    (inuse : mem root ≠ .vacant) : out root = mem root := by
  induction changes generalizing mem with
  | nil => cases ok; rfl
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,start,tail⟩ := Option.bind_eq_some_iff.mp ok
    have eq := keeps_step all start inuse
    exact (ih tail (eq ▸ inuse)).trans eq

theorem shake : Closed (owner .shake []) := by
  refine .record _ _ _ ?_
  intro v h
  cases List.mem_singleton.mp h
  refine .record _ _ _ ?_
  intro v h
  cases List.mem_singleton.mp h
  exact .array [] (by simp)

theorem slots (ok : effects mem [owner .shake []] changes = some out) (i : Nat) :
    out (.localSlot i) = mem (.localSlot i) := by
  apply local_unchanged ok
  intro p a reached
  rw [no_target (by simpa using shake : ∀ t ∈ [owner .shake []], Closed t)] at reached
  contradiction

theorem occupied (ok : effects mem [owner .shake []] changes = some out)
    (inuse : mem root ≠ .vacant) : out root = mem root :=
  keeps_run (by simpa using shake : ∀ t ∈ [owner .shake []], Closed t) ok inuse

/-- Relocation through a callee frame needs to preserve only cells used by
    successful loads. No assumption is made about vacant allocation slots. -/
theorem kept_load (preserve : ∀ q, mem (push q) ≠ .vacant → after (push q) = mem (push q))
    (addr : Address) (hit : (address push addr).load mem = some v) :
    (address push addr).load after = some v := by
  induction addr generalizing v with
  | root q =>
    rw [address,Address.load] at hit ⊢
    rw [preserve q (by intro vacant; rw [vacant] at hit; contradiction)]
    exact hit
  | staticText s => exact hit
  | field a _ _ ih | element a _ ih | metadata a ih | slice a _ ih =>
    rw [address,Address.load] at hit ⊢
    obtain ⟨d,got,h⟩ := Option.bind_eq_some_iff.mp hit
    rw [ih got]
    exact h

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotProtection
