module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedVisible

@[expose] public section
/-!
# Drops of owned length results and byte vectors preserve reachable storage
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedDrops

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
/-- An owned aggregate contains no references. This covers length
    results and vectors of bytes or pairs of indices and digests. -/
inductive Owned : Datum → Prop
  | bits (n : Nat) : Owned (.bits n)
  | data {xs : List Datum} (d : Nat) (tag : Option Nat)
      (contents : ∀ x ∈ xs, Owned x) : Owned (.data d tag xs)
  | tuple {xs : List Datum} (contents : ∀ x ∈ xs, Owned x) : Owned (.tuple xs)
  | array {xs : List Datum} (contents : ∀ x ∈ xs, Owned x) : Owned (.array xs)
  | vector {xs : List Datum} (contents : ∀ x ∈ xs, Owned x) : Owned (.vector xs)

theorem result_owned (len : Option Nat) : Owned (lengthResult len) := by
  cases len <;> apply Owned.data <;> intro x hx <;> rw [List.mem_singleton] at hx <;> subst x
  · apply Owned.data
    simp
  · exact .bits _

theorem vector_owned (msg : Bytes) : Owned (.vector (encode msg)) := by
  apply Owned.vector
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact .bits _

theorem Owned.no_target (h : Owned v) : v.target = none := by cases h <;> rfl

theorem Owned.fields (h : Owned v) (got : v.fields form = some xs) :
    ∀ x ∈ xs, Owned x := by
  cases h <;> cases form <;> try contradiction
  all_goals
    rw [Datum.fields] at got
    split at got <;> first | contradiction | cases got; assumption

theorem Owned.elements (h : Owned v) (got : v.elements = some xs) :
    ∀ x ∈ xs, Owned x := by
  cases h <;> try contradiction
  all_goals cases got; assumption

theorem Owned.followed (h : Owned v) (got : follow mem [v] path = some y) : Owned y := by
  induction path generalizing y with
  | arg k =>
    rw [follow] at got
    obtain ⟨x,hit,read⟩ := Option.bind_eq_some_iff.mp got
    cases present read
    rwa [List.mem_singleton.mp (List.mem_of_getElem? hit)]
  | field p f k ih | element p k ih =>
    rw [follow] at got
    obtain ⟨obj,prev,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨xs,seen,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨x,hit,read⟩ := Option.bind_eq_some_iff.mp got
    cases present read
    first
    | exact (ih prev).fields seen _ (List.mem_of_getElem? hit)
    | exact (ih prev).elements seen _ (List.mem_of_getElem? hit)
  | deref p ih =>
    rw [follow] at got
    obtain ⟨obj,prev,got⟩ := Option.bind_eq_some_iff.mp got
    rw [(ih prev).no_target] at got
    contradiction

theorem Owned.blocked (h : Owned v) (got : (follow mem [v] path).bind Datum.target = some a) :
    False := by
  obtain ⟨obj,prev,seen⟩ := Option.bind_eq_some_iff.mp got
  rw [(h.followed prev).no_target] at seen
  contradiction

theorem Owned.keeps (h : Owned v) (ok : effects mem [v] changes = some after) (k : Nat) :
    after (.localSlot k) = mem (.localSlot k) :=
  local_unchanged ok (fun _ _ got => (h.blocked got).elim)
/-- Allocations by drop glue can use only vacant cells, and updates
    require a reference reachable from the moved value. -/
theorem Owned.live (h : Owned v)
    (ok : changes.foldlM (HayateRustUllbcEffects.apply base [v]) mem = some after)
    (occupied : mem root ≠ .vacant) : after root = mem root := by
  induction changes generalizing mem with
  | nil => cases ok; rfl
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    have kept : mid root = mem root := by
      cases c with
      | update path x =>
        obtain ⟨a,_,dest,_⟩ := HayateRustUllbcEffects.applied first
        exact (h.blocked dest).elim
      | allocate id x =>
        simp only [HayateRustUllbcEffects.apply,destination,Option.bind_eq_bind,
          Option.bind_some] at first
        split at first <;> try contradiction
        rename_i unused
        cases first
        apply HayateRustUllbcStore.away
        rintro rfl
        exact occupied unused
    exact (ih tail (by rwa [kept])).trans kept

theorem Owned.retains (h : Owned v) (ok : effects mem [v] changes = some after)
    (vis : Visible base mem) : Visible base after := by
  intro q occupied
  have same := vis q occupied
  exact (h.live ok (same ▸ live_value occupied : mem (push q) ≠ .vacant)).trans same
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedDrops
