module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathChanges
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReturns

@[expose] public section
/-!
# Scalar safety for each borrowed call in the Merkle verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathReplies

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand Value BinOp)
open HayateRustUllbcHeap (Heap Datum Root Address operand)
open HayateRustUllbcMerkleEntry (method raw top)
open HayateRustUllbcStore (replace write store)
open HayateRustUllbcDriver (Handler Next Receipt block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCall (Request Reply Service prepare invoke)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcRvalue (step assign evaluate ascribe binary borrow calculate)
open HayateRustUllbcPhases (phases instructions Phase Action)
open HayateRustUllbcBlock (tick act beforeExit)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcMove (take takeAll original)
open HayateRustUllbcPathWalk (Facts Copied Walk Recorded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem after post out cur : Heap} {bb : BasicBlock} {term : End}
    {x y : Operand} {v w : Datum} {src : Place} {rhs : Value} {st : Step}
    {svc : Service} {ph : Phase} {i j k d t n : Nat} {xs : List Operand}
    {vs : List Datum} {inv : Invocation} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {s : S} {h : Handler S}

open HayateRustUllbcReceipt (atState)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcHashState (Read)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcPathWalk (PathRun)
variable {codec : Codec} {eval : Eval} {p : Local} {orders : Order S} {read : Read}
    {env : Handler S} {fuel depth : Nat} {req : Request} {ans : Reply}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth

open HayateRustUllbcPathChanges (Safe safe_local)
open HayateRustUllbcPathCalls (request info localCalls responding)
open HayateRustUllbcCall (respond)
open HayateRustUllbcInput (call)
open HayateRustUllbcWriteback (reply_iff)
open HayateRustUllbcDriver (answer)

def builtin (inv : Invocation) :=
  (call inv).any fun op => !HayateRustUllbcEval.imported op

theorem scalar_return (simple : builtin inv = true) (eq : req.invocation = inv)
    (ok : respond svc mem req = some ans) :
    Safe ans ∧ ∃ n, ans.value = .bits n := by
  unfold builtin at simple
  cases kind : call inv with
  | none => rw [kind] at simple; contradiction
  | some op =>
    rw [kind,Option.any_some,Bool.not_eq_true'] at simple
    rw [← eq] at kind
    rw [HayateRustUllbcCall.internal kind simple] at ok
    obtain ⟨n,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨.inl rfl,n,rfl⟩

theorem answered (ok : respond (atState h method j s) mem req = some ans) :
    ∃ t ev, answer h method j s mem req = some (ans,t,ev) := by
  rw [respond] at ok
  obtain ⟨op,kind,done⟩ := Option.bind_eq_some_iff.mp ok
  simp only [answer,kind,Option.bind_eq_bind,Option.bind_some]
  cases op with
  | external x =>
    obtain ⟨⟨res,t⟩,go,eq⟩ := Option.map_eq_some_iff.mp
      (show (h method j s mem req).map Prod.fst = some ans from done)
    cases eq
    exact ⟨t,_,by rw [go]; rfl⟩
  | _ =>
    obtain ⟨n,got,eq⟩ := Option.map_eq_some_iff.mp done
    cases eq
    exact ⟨s,none,by dsimp only; rw [got]; rfl⟩

def decl (j : Nat) := if j = 2 then 2460 else if j = 103 then 2677 else (info j).decl
def routed (j : Nat) := j = 2 ∨ j = 103 ∨ j ∈ localCalls

def actual (j : Nat) (vs : List Datum) : Request :=
  ⟨site method j,.direct (decl j),vs⟩

theorem empty (ok : respond (atState run₀ method 2 s) mem (actual 2 vs) = some ans) :
    Safe ans := by
  have kind : call (actual 2 vs).invocation = some (.external (site method 2)) := rfl
  rw [HayateRustUllbcCall.external kind] at ok
  change ((HayateRustUllbcSliceServices.empty vs).map (fun a => (a,s))).map Prod.fst =
    some ans at ok
  obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨v,g,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold HayateRustUllbcSliceServices.empty at g
  split at g <;> try contradiction
  cases g
  exact .inl rfl

theorem node (ok : respond (atState run₀ method 103 s) mem (actual 103 vs) = some ans) :
    Safe ans := by
  have kind : call (actual 103 vs).invocation = some (.external (site method 103)) := rfl
  rw [HayateRustUllbcCall.external kind,atState] at ok
  obtain ⟨⟨a,t⟩,go,rfl⟩ := Option.map_eq_some_iff.mp ok
  have impl : HayateRustUllbcTargets.implementation method 103 (actual 103 vs).func =
      some HayateRustSource.internalNode.id := by
    change HayateRustUllbcTargets.implementation method 103 (.direct 2677) = _
    decide +kernel
  obtain ⟨_,_,_,frame⟩ := (HayateRustUllbcStack.internal_iff impl).mp go
  have updates := (reply_iff.mp frame.returned).2
  rw [(HayateRustUllbcDigestReturns.at_method (i := HayateRustSource.internalNode.id)
    (by decide +kernel)).2.1] at updates
  exact .inl (Option.some.inj (HayateRustUllbcWriteback.updates_iff.mpr updates)).symm

theorem handled (where₀ : routed j)
    (ok : respond (atState run₀ method j s) mem (actual j vs) = some ans) :
    Safe ans := by
  by_cases first : j = 2
  · subst j; exact empty ok
  by_cases node₀ : j = 103
  · subst j; exact node ok
  have local₀ := (where₀.resolve_left first).resolve_left node₀
  have eq : actual j vs = request j vs := by
    simp only [actual,decl,ite_eq_right first,ite_eq_right node₀,request]
  rw [eq] at ok
  obtain ⟨t,ev,done⟩ := answered ok
  rw [responding local₀] at done
  obtain ⟨_,value,e⟩ := Option.map_eq_some_iff.mp done
  cases e
  exact safe_local value
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathReplies
