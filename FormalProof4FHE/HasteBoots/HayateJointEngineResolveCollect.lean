module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveRows

@[expose] public section
/-! Evaluate the fallible iterator lazily, stopping on Err. At the exit, every packed group appears in the order used in the opening proof. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

open Directory (Group owner height layout width rep)
open WhirTableSlots (Valid count)
open HayateRustGroups (Packed Prefix)
namespace Index
variable (a : Tables t) (ok : WhirTableSlots.Valid a cap) (fit : cap < 2^64) (g : Group a)

def prepend (v : Slot) : Except Slot (List Slot) → Except Slot (List Slot)
  | .ok vs => .ok (v::vs)
  | .error err => .error err

def walk (env : Slot) : List Slot → Option (Except Slot (List Slot))
  | [] => some (.ok [])
  | x::xs =>
    match callGroup H env x with
    | some (.data 0 vals) => (walk env xs).map (prepend (vals 0))
    | some err => some (.error err)
    | none => none

def collect (env input : Slot) : Option Slot :=
  (walk H env (Source.collect id input)).map fun
    | .ok vs => Deferred.ok (ofList id vs).cell
    | .error err => err

theorem walk_eq (env : Slot) (x y : Fin n → Slot) (P : Fin n → Prop)
    (one : ∀ i, callGroup H env (x i) = some (if P i then Deferred.ok (y i) else wrong)) :
    walk H env (List.ofFn x) =
      some (if ∀ i, P i then .ok (List.ofFn y) else .error wrong) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,walk,one]
    simp only [Fin.forall_fin_succ]
    by_cases h : P 0
    · simp only [h,ite_true,true_and]
      change (walk H env _).map (prepend (y 0)) = _
      rw [ih _ (fun i => y i.succ) (fun i => P i.succ) (fun i => one i.succ)]
      split <;> rfl
    rw [ite_eq_right h,ite_eq_right (fun v => h v.1)]
    rfl

def list (gs : Packed) := ofList unpack gs

theorem success (limit : t < 2^64) :
    collect H (capture a).cell (list (indices a ok)).cell =
      some (if Directory.resolve a ok fit H then
        Deferred.ok (Context.groups (layout a ok)).cell else wrong) := by
  have eq := walk_eq H (capture a).cell (unpack ∘ entry a ok)
    (Context.group (layout a ok)) (verify H a ok fit) (by
      intro x
      simp only [Function.comp_apply,one H a ok fit x limit]
      congr 2)
  rw [collect,list,indices,Source.collect_ofList,List.map_ofFn]
  simp only [Function.id_comp]
  rw [eq]
  by_cases pass : Directory.resolve a ok fit H
  · rw [ite_eq_left ((all H a ok fit).mpr pass),ite_eq_left pass]
    have same : ofList id (List.ofFn (Context.group (layout a ok))) = Context.groups (layout a ok) :=
      view_eq id (Context.group (layout a ok))
    change some (Deferred.ok (ofList id (List.ofFn (Context.group (layout a ok)))).cell) = _
    rw [same]
  rw [ite_eq_right (mt (all H a ok fit).mp pass),ite_eq_right pass]
  rfl

theorem trace_result {gs : Packed} {left : ℕ} (trace : Prefix a t left gs)
    (limit : t < 2^64) :
    collect H (capture a).cell (list gs).cell =
      some (if Directory.resolve a ok fit H then
        Deferred.ok (Context.groups (layout a ok)).cell else wrong) := by
  rw [packed a ok trace,success H a ok fit limit]

end Index

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
