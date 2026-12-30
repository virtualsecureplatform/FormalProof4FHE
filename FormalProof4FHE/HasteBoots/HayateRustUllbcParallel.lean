module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcClosure

@[expose] public section
/-!
# Evaluate the actual worker closures for a complete linearization of try_for_each
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParallel

open HayateRustSource (sourceBody siteHooks count resultImplementation workerImplementation
  workerRange workerResult workerProducer Producer releaseLayout)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply Service Function prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcStore (replace)
open HayateRustUllbcStack (Child Imports Frame handler children)
open HayateRustUllbcExit (Dispose success)
open HayateRustUllbcLocalLibrary (Local library observer)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustMir (SiteRef)
open HayateRustUllbcWorkerInputs
open HayateRustUllbcWorkerAdapters (active converted)
open HayateRustUllbcWorkerSites (verified)
open HayateRustUllbcStack (child_iff)
open HayateRustUllbcStackReturn (good_iff)
open HayateRustUllbcReplay (Good)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u n c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref job : SiteRef}
    {enumerated : Bool} {p : Local} {op : Producer}
variable {xs : List Datum}
variable {a : Plan} {f : Function} {l : Nat}
variable {q : S} {order : List Nat} {v : Datum}
/-- Propose any linearization, including orders determined by the
    caller state. Only permutations of all item indices are used. -/
abbrev Order (S : Type) := Nat → Nat → S → Heap → Request → List Nat

def select (a : Plan) (order : List Nat) : List Nat :=
  if order.Perm (List.range a.items.length) then order else List.range a.items.length

theorem complete (a : Plan) (order : List Nat) :
    (select a order).Perm (List.range a.items.length) := by
  unfold select
  split
  · assumption
  · exact .refl _

def accepted : Reply := ⟨.data workerResult (some 0) [.tuple []],[]⟩
/-- The successful result is unit. Propagate the first error in this
    linearization. Malformed results and escaping writes are rejected. -/
def check : Reply → Option Bool
  | ⟨.data decl (some 0) [.tuple []],[]⟩ => if decl = workerResult then some true else none
  | ⟨.data decl (some 1) [e],[]⟩ =>
    if decl = workerResult ∧ e.present.isSome then some false else none
  | _ => none

def run (child : Child S) (k : Nat) (mem : Heap) (a : Plan) :
    List Nat → S → Option (Reply × S)
  | [], s => some (accepted,s)
  | j :: rest, s => do
    let (ans,t) ← child k s (a.heap mem) (a.values j)
    if ← check ans then run child k mem a rest t else some (ans,t)

theorem passed : check ans = some true ↔ ans = accepted := by
  constructor
  · intro ok
    unfold check at ok
    split at ok <;> try contradiction
    all_goals split at ok <;> try contradiction
    subst_vars
    rfl
  · rintro rfl
    rfl

theorem failed (bad : check ans = some false) : success ans.value = false := by
  unfold check at bad
  split at bad <;> try contradiction
  all_goals split at bad <;> try contradiction
  rfl

theorem ok : success accepted.value = true := by
  change (releaseLayout.resultDecl workerResult && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified.2.2,rfl⟩
/-- The callback sees shared Rust arguments and a fresh frame,
    while state is threaded in the chosen encounter order. -/
inductive Each (lib : Imports S) (cleanup : Dispose) (fuel depth k : Nat) (mem : Heap) (a : Plan) :
    List Nat → S → S → Prop
  | nil (s : S) : Each lib cleanup fuel depth k mem a [] s s
  | cons {j d : Nat} {rest : List Nat} {s q t : S} {post : Heap}
      (nested : depth = d+1)
      (head : Frame lib cleanup fuel d k s (a.heap mem) (a.values j) post accepted q)
      (tail : Each lib cleanup fuel depth k mem a rest q t) :
      Each lib cleanup fuel depth k mem a (j :: rest) s t

theorem executed (h : Each lib cleanup fuel depth k mem a order s t) :
    run (children lib cleanup fuel depth) k mem a order s = some (accepted,t) := by
  induction h with
  | nil => rfl
  | cons nested frame _ ih =>
    rw [nested] at ih ⊢
    rw [run,child_iff.mpr ⟨_,frame⟩]
    exact ih
theorem all_frames (ran : run (children lib cleanup fuel depth) k mem a order s = some (ans,t))
    (good : success ans.value = true) :
    ans = accepted ∧ Each lib cleanup fuel depth k mem a order s t := by
  induction order generalizing s with
  | nil => cases ran; exact ⟨rfl,.nil _⟩
  | cons j rest ih =>
    rw [run] at ran
    obtain ⟨⟨r,q⟩,one,next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨flag,h,res⟩ := Option.bind_eq_some_iff.mp next
    cases flag with
    | false =>
      cases res
      have bad := failed h
      rw [bad] at good
      contradiction
    | true =>
      obtain rfl := passed.mp h
      obtain ⟨eq,tail⟩ := ih res
      refine ⟨eq,?_⟩
      cases depth with
      | zero => contradiction
      | succ depth =>
        obtain ⟨_,frame⟩ := child_iff.mp one
        exact .cons rfl frame tail

theorem accepted_iff :
    run (children lib cleanup fuel depth) k mem a order s = some (accepted,t) ↔
      Each lib cleanup fuel depth k mem a order s t :=
  ⟨fun h => (all_frames h ok).2,executed⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParallel
