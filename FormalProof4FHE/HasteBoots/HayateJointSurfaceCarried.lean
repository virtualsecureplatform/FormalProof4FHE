module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceManifest

@[expose] public section
/-! Recover the commitment arrays in both roles, including the scalar direct input and the two delayed borrow groups. -/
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
variable {q' : Arrays} {mainHelper keyHelper : Digest} {key : HayateSetupBytes.Setup}
    {gates' : Fin k → Gate v} {acc : Fin k → Acc} {proof : Value α}

/-- Typed field projection alone determines the data. These identities
are independent of the lengths of the submitted arrays. -/
structure Projection (q : Arrays) (s : Surface) (proof : Value α) : Prop where
  main : ((submitted s proof).get 1).get (if prefixed s.kind then 2 else 1) =
    shape s.kind (pack q.main)
  key : (((submitted s proof).get 1).get (keySlot s.kind)).get 0 = shape s.kind (pack q.key)
  initial : prefixed s.kind = false →
    ((submitted s proof).get 1).get 2 = shape s.kind (Values.roots q.initial)
  mainBorrow : (((submitted s proof).get 1).get 5).get 0 = shape s.kind (pack q.mainBorrow)
  keyBorrow : ((((submitted s proof).get 1).get (keySlot s.kind)).get 3).get 0 =
    shape s.kind (pack q.keyBorrow)

theorem carried {xs : List (List Digest)} (prof : Profiled i v k) (size : Rectangle k n xs) :
    shape (α := α) i (pack xs) =
      if singleGate i then Values.roots (List.ofFn (vector n (xs.headD []))) else
        rows (fun j : Fin k => if hj : j.val < carryCount v k then
          List.ofFn (grid (carryCount v k) n xs ⟨j.val,hj⟩) else []) := by
  by_cases one : singleGate i = true
  · obtain ⟨rfl,rfl⟩ := (Roster.direct_iff prof).mp one
    rw [shape,ite_eq_left one,ite_eq_left one,direct_tail size]
  have count : carryCount v k = k := by
    rw [carryCount,ite_eq_right (mt (Roster.direct_iff prof).mpr one)]
  rw [shape,ite_eq_right one,ite_eq_right one]
  simp only [count,Fin.isLt,↓reduceDIte]
  exact (rows_exact size).symm

theorem packet (prof : Profiled s.kind v k) (proj : Projection q' s proof)
    (size : Sized q' v k) :
    Roster.Submitted (session q' key mainHelper keyHelper gates' acc) s proof := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · change _ = shape s.kind
        (rows (fun i : Fin k => List.ofFn (grid k 17 q'.main i)))
      rw [rows_exact size.main]
      exact proj.main
    · intro _ mode
      have off := prof.prefixFlag
      rw [mode] at off
      change _ = shape s.kind (Values.roots (List.ofFn (vector (initialCount v k) q'.initial)))
      rw [vector_exact size.initial]
      exact proj.initial off
    exact proj.mainBorrow.trans (carried prof size.mainBorrow)
  refine ⟨?_,fun h => by contradiction,?_⟩
  · change _ = shape s.kind
      (rows (fun i : Fin k => List.ofFn (grid k 14 q'.key i)))
    rw [rows_exact size.key]
    exact proj.key
  exact proj.keyBorrow.trans (carried prof size.keyBorrow)

end Manifest

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
