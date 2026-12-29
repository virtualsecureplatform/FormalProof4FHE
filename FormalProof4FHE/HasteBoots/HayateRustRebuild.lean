module
public import FormalProof4FHE.HasteBoots.HayateRustBlockChoices

@[expose] public section
/-!
# An evaluation tree for every successful projected control execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRebuild

open HayateRustMir HayateRustCalls HayateRustSource HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustCells HayateRustSupply HayateRustOperate HayateRustAtFrame
open HayateRustMarshal (Powers Faithful)
open HayateRustEntrypoint HayateRustOffers
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {a : Call α} {x y : S} {i depth : Nat}
    {pow : Powers α} {cmp : HayateRustComparators.Operations α}
    {rule : Rule α S} {names : String → Value α}
open HayateRustInstructions (OperandRule general)
variable {g : OperandRule α}

variable {v : Span α S} {target : Target}
    {u f : Inputs α S} {path : List Nat}

/-- Calls can repeat the same method, site, arguments and answer.
The list index distinguishes their subtrees even in this case. -/
def graft (r : Register) (code : List (Input α S)) (sons : Nat → Inputs α S) :
    Inputs α S where
  initialTags keys := match keys.reverse with
    | [] => r
    | j :: left => (sons j).initialTags left.reverse
  frames keys := match keys.reverse with
    | [] => code
    | j :: left => (sons j).frames left.reverse

def empty : Inputs α S :=
  ⟨fun _ _ => 0,fun _ => []⟩

def Embedded (u : Inputs α S) (path : List Nat) (f : Inputs α S) :=
  ∀ keys : List Nat, u.initialTags (keys ++ path) = f.initialTags keys ∧
    u.frames (keys ++ path) = f.frames keys

theorem descent {r : Register} {code : List (Input α S)} {sons : Nat → Inputs α S}
    (h : Embedded u path (graft r code sons)) (j : Nat) :
    Embedded u (j :: path) (sons j) := by
  intro keys
  simpa [graft] using h (keys ++ [j])

def Encodes (pow : Powers α) (cmp : HayateRustComparators.Operations α)
    (names : String → Value α) (rule : Rule α S) (depth : Nat)
    (target : Target) (v : Span α S) (f : Inputs α S) :=
  ∀ u path, Embedded u path f → check pow cmp names rule u depth path target v = true

theorem complete (reflect : HayateRustComparators.Reflects cmp) (gp : Complete g pow)
    (h : ExecutesWith g cmp (environment names) rule depth target v.call v.start v.stop) :
    ∃ f, Encodes pow cmp names rule depth target v f := by
  induction depth generalizing target v with
  | zero => cases h
  | succ n ih =>
    cases target with
    | foreign => exact ⟨empty,fun _ _ _ => rfl⟩
    | body i =>
      obtain ⟨_,r,xs,actual,step⟩ := h
      have success := HayateRustCallLists.returned_success reflect actual
      obtain ⟨code,walk⟩ := HayateRustBlockChoices.from_path
        (q := context pow names i v.call) gp (HayateRustAddresses.valid i) actual success
      have atIndex : ∀ j : Nat, ∃ f : Inputs α S, ∀ ref z,
          xs[j]? = some (.call ref true z) →
          Encodes pow cmp names rule n ((methods i).sites ref.letter).target z f := by
        intro j
        cases hit : xs[j]? with
        | none => exact ⟨empty,fun _ _ eq => by cases eq⟩
        | some t =>
          cases t with
          | test => exact ⟨empty,fun _ _ eq => by cases eq⟩
          | call ref flag z =>
            cases flag with
            | false => exact ⟨empty,fun _ _ eq => by cases eq⟩
            | true =>
              have child := (facts reflect actual).calls ⟨ref.letter,true,z⟩
                (List.mem_flatMap.mpr ⟨_,List.mem_iff_getElem?.mpr ⟨j,hit⟩,List.mem_cons_self⟩)
              rw [← (compiled_methods i).table] at child
              obtain ⟨f,hf⟩ := ih (v := z) child
              exact ⟨f,fun _ _ e => by cases e; exact hf⟩
      obtain ⟨sons,ok⟩ := Classical.axiomOfChoice atIndex
      refine ⟨graft r code sons,?_⟩
      intro u path embed
      have made : visit pow cmp names u path i v.call v.start = some (xs,v.stop) := by
        obtain ⟨left,right⟩ := embed []
        change u.initialTags path = r at left
        change u.frames path = code at right
        rw [visit,left,right]
        exact walk
      rw [check,made]
      simp only [step, and_self, ite_true]
      apply List.all_eq_true.mpr
      rintro ⟨t,j⟩ mem
      cases t with
      | test => rfl
      | call ref flag z =>
        cases flag
        · rfl
        · exact ok j ref z (List.mem_zipIdx_iff_getElem?.mp mem) u _ (descent embed j)
theorem accessible (reflect : HayateRustComparators.Reflects cmp)
    (h : ReturnsWith g cmp (environment names) rule i a x y)
    (gp : Complete g pow) :
    ∃ depth f, run pow cmp names rule f depth i a x = some y := by
  obtain ⟨n,h⟩ := h
  obtain ⟨f,good⟩ := complete (v := ⟨a,x,y⟩) reflect gp h
  have pass := good f [] (fun keys => by simp)
  refine ⟨n,f,?_⟩
  cases n with
  | zero => cases h
  | succ n =>
    cases e : visit pow cmp names f [] i a x with
    | none => simp [check,e] at pass
    | some result =>
      obtain ⟨xs,z⟩ := result
      have same : z = y := by
        by_cases same : z = y
        · exact same
        · simp [check,e,same] at pass
      subst z
      rw [run,e]
      exact ite_eq_left pass

/-- Exactness for the operand relation used by the general Rust
execution semantics. This includes *all* accepted call trees, with
no fixed loop, depth or callback limit. -/
theorem exact (reflect : HayateRustComparators.Reflects cmp) :
    Returns cmp (environment names) rule i a x y ↔
      ∃ depth f, run residue cmp names rule f depth i a x = some y := by
  constructor
  · exact fun h => accessible reflect h total
  · rintro ⟨_,_,h⟩
    exact returned lawful h
end
end FormalProof4FHE.HasteBoots.HayateRustRebuild
