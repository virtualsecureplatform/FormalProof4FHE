module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathBits
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathCalls

@[expose] public section
/-!
# Vector updates cannot change an unrelated word into another scalar
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathChanges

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

open HayateRustUllbcPathBits (Earlier unchanged)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcPathCalls (Operation respond)
open HayateRustUllbcVectors (update)
variable {addr : Address} {ans : Reply} {op : Operation}

/-- A vector push may update a place whose address came from a reference.
    Even at the root of that place the contents are an aggregate. -/
theorem nonword (ok : store mem addr v = some post) (other : v.bits? = none) :
    Earlier mem post := by
  induction addr generalizing v with
  | root src =>
    cases src <;> simp only [store,Option.some.injEq] at ok <;> try contradiction
    all_goals
      cases ok
      intro d n got
      unfold replace at got
      split at got
      · subst v
        contradiction
      exact got
  | field a form k ih =>
    rw [store] at ok
    obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,_,next⟩ := Option.bind_eq_some_iff.mp run
    split at next
    · exact ih next (by cases form <;> rfl)
    contradiction
  | element a k ih =>
    rw [store] at ok
    obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp ok
    cases x <;> try contradiction
    all_goals
      simp only at run
      split at run
      · exact ih run rfl
      contradiction
  | slice a n ih =>
    cases v <;> try contradiction
    rw [store] at ok
    obtain ⟨obj,_,next⟩ := Option.bind_eq_some_iff.mp ok
    cases obj <;> try contradiction
    all_goals
      simp only at next
      split at next <;> first | contradiction | exact ih next rfl
  | staticText | metadata => contradiction

def Safe (ans : Reply) :=
  ans.changes = [] ∨ ∃ xs, ans = update xs

theorem Safe.keeps (safe : Safe ans) (ok : effects mem vs ans.changes = some post) :
    Earlier mem post := by
  rcases safe with nil|⟨xs,rfl⟩
  · rw [nil] at ok
    cases ok
    exact unchanged
  change ([_] : List Change).foldlM _ mem = some post at ok
  rw [List.foldlM_cons] at ok
  obtain ⟨cur,run,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [HayateRustUllbcEffects.apply] at run
  obtain ⟨a,_,write₀⟩ := Option.bind_eq_some_iff.mp run
  exact nonword (addr := a) (v := .vector xs) write₀ rfl

theorem mapped {A : Type} {result : Option A} {f : A → Datum}
    (ok : result.map (fun a => (⟨f a,[]⟩ : Reply)) = some ans) : Safe ans := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact .inl rfl

theorem safe_local (ok : respond mem vs op = some ans) : Safe ans := by
  cases op
  case reserve =>
    rw [respond] at ok
    unfold HayateRustUllbcVectors.eval at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact .inl rfl
  case append =>
    rw [respond] at ok
    unfold HayateRustUllbcVectors.eval at ok
    split at ok <;> try contradiction
    obtain ⟨xs,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,_,done⟩ := Option.bind_eq_some_iff.mp rest
    split at done <;> try contradiction
    cases done
    exact .inr ⟨_,rfl⟩
  case index =>
    rw [respond] at ok
    unfold HayateRustUllbcVectors.eval at ok
    split at ok <;> try contradiction
    rw [HayateRustUllbcVectors.element] at ok
    obtain ⟨xs,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .inl rfl
  case length =>
    rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try contradiction
    exact mapped (f := Datum.bits) (result := HayateRustUllbcEval.vectorLen mem x) ok
  case equal =>
    rw [respond] at ok
    exact mapped (f := id) ok
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathChanges
