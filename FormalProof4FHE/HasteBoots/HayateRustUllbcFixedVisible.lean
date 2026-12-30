module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSteps

@[expose] public section
/-!
# Keep the caller's occupied locations visible across local operations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedVisible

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
/-- A destructor may allocate in a vacant cell. Every occupied
    address from the caller still has its original contents. -/
def Visible (base mem : Heap) : Prop :=
  ∀ q, base q ≠ .vacant → mem (push q) = value push (base q)

theorem visible (im : Mirror base mem) : Visible base mem := fun q _ => im q

theorem Visible.change (vis : Visible base mem)
    (same : ∀ q, after (push q) = mem (push q)) : Visible base after :=
  fun q h => (same q).trans (vis q h)

theorem Visible.write (vis : Visible base mem) (d : Nat) (v : Datum) :
    Visible base (replace mem (.localSlot d) v) := by
  apply vis.change
  intro q
  cases q <;> rfl

theorem Visible.same (vis : Visible base mem) (im : Mirror base after)
    (got : a.load base = some v) :
    (address push a).load mem = (address push a).load after := by
  induction a generalizing v with
  | root q =>
    have live : base q ≠ .vacant := by
      rw [Address.load] at got
      intro dead
      rw [dead] at got
      contradiction
    rw [address,Address.load,Address.load,vis q live,im q]
  | staticText => rfl
  | _ =>
    rename_i ih
    rw [Address.load] at got
    obtain ⟨obj,h,_⟩ := Option.bind_eq_some_iff.mp got
    rw [address,Address.load,Address.load,ih h]

theorem Visible.load (vis : Visible base mem) (got : a.load base = some v) :
    (address push a).load mem = some (value push v) := by
  have im := mirror 0 base []
  rw [vis.same im got,im.load,got]
  rfl

theorem live_value (live : v ≠ .vacant) : value push v ≠ .vacant := by
  cases v <;> simp_all only [value,ne_eq,not_true_eq_false,not_false_eq_true,reduceCtorEq]

/-- A serialization argument has the same interpretation through
    relocations, local writes, moves and drops preceding either call. -/
def Encoded (codec : Codec) (i : Nat) (base : Heap) (a : Address) (buf : Buffers) :=
  ∀ {mem}, Visible base mem → codec i mem (address push a) = some buf
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedVisible
