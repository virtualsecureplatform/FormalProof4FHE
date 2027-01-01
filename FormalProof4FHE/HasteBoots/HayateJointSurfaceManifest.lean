module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReachable

@[expose] public section
/-! Construct both transcript headers from the same public banks, gate words, accumulators and Rust commitment arrays. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}
open HayateStatementWords (Acc Gate)
open HayateSetupBytes (Roots mainContexts keyContexts)
open HayateParentBytes (direct)
open Roster (shape rows coefficients carries tail)
open Inventory (Labels)
namespace Manifest

/-- Arrays of PCS commitment digests. The direct API is represented
by a single row in each array. -/
structure Arrays where
  main : List (List Digest)
  key : List (List Digest)
  initial : List Digest
  mainBorrow : List (List Digest)
  keyBorrow : List (List Digest)

def vector {X : Type} [Inhabited X] (n : ℕ) (xs : List X) (i : Fin n) : X :=
  xs[i.val]?.getD default

theorem vector_exact {X : Type} [Inhabited X] {xs : List X} (size : xs.length = n) :
    List.ofFn (vector n xs) = xs := by
  apply List.ext_getElem
  · rw [List.length_ofFn,size]
  intro j hj h
  rw [List.getElem_ofFn,vector,List.getElem?_eq_getElem h,Option.getD_some]

def Rectangle (k n : ℕ) (xs : List (List Digest)) :=
  xs.length = k ∧ ∀ row ∈ xs, row.length = n

def grid (k n : ℕ) (xs : List (List Digest)) (i : Fin k) : Roots n :=
  vector n (vector k xs i)

def pack (xs : List (List Digest)) : Value α :=
  .fields (xs.map Values.roots)

variable {xs' : List (List Digest)} {q' : Arrays}

theorem dimension (size : Rectangle k n xs') (j : Fin k) :
    List.ofFn (grid k n xs' j) = vector k xs' j := by
  apply vector_exact
  have valid : j.val < xs'.length := j.isLt.trans_eq size.1.symm
  rw [vector,List.getElem?_eq_getElem valid,Option.getD_some]
  exact size.2 _ (List.getElem_mem _)

theorem rows_exact (size : Rectangle k n xs') :
    rows (α := α) (fun i => List.ofFn (grid k n xs' i)) = pack xs' := by
  rw [rows,pack]
  apply congrArg Value.fields
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,size.1]
  intro j hj he
  rw [List.getElem_ofFn,dimension size,List.getElem_map]
  rw [vector,List.getElem?_eq_getElem (by simpa using he),Option.getD_some]

theorem direct_tail (size : Rectangle 1 n xs') :
    Values.roots (α := α) (List.ofFn (vector n (xs'.headD []))) = (pack xs').get 0 := by
  rcases xs' with _|⟨r,ss⟩
  · have len := size.1; contradiction
  have fit := size.2 r List.mem_cons_self
  change Values.roots (List.ofFn (vector n r)) = _
  rw [vector_exact fit]
  rfl

structure Sized (q : Arrays) (v : Version) (k : ℕ) : Prop where
  main : Rectangle k 17 q.main
  key : Rectangle k 14 q.key
  initial : q.initial.length = initialCount v k
  mainBorrow : Rectangle k 2 q.mainBorrow
  keyBorrow : Rectangle k 12 q.keyBorrow

def session (q : Arrays) (key : HayateSetupBytes.Setup) (mainHelper keyHelper : Digest)
    (gates : Fin k → Gate v) (acc : Fin k → Acc) : Session v k where
  x := (key,mainContexts key mainHelper keyHelper,gates,grid k 17 q.main,
    vector (initialCount v k) q.initial,grid (carryCount v k) 2 q.mainBorrow,acc)
  y := (key.2.2,keyContexts key.2.2 keyHelper,acc,fun i => (gates i).2.1,fun i => (gates i).2.2,
    grid k 14 q.key,grid (carryCount v k) 12 q.keyBorrow)
  rotationTail := vector 2 (q.mainBorrow.headD [])
  switchingTail := vector 12 (q.keyBorrow.headD [])

end Manifest

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
