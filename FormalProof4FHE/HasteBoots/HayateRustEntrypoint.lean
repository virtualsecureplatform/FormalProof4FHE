module
public import FormalProof4FHE.HasteBoots.HayateRustOperate

@[expose] public section
/-!
# Evaluate a finite tree of normal Rust calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustEntrypoint

open HayateRustMir HayateRustCalls HayateRustSource HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustCells HayateRustSupply HayateRustOperate HayateRustAtFrame
open HayateRustMarshal (Powers Faithful)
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

/-- A list of choices per frame, identified by its sequence of call
positions in the nesting tree. The input contains no method identifiers,
basic block numbers or control paths. -/
structure Inputs (α S : Type) where
  initialTags : List Nat → Register
  frames : List Nat → List (HayateRustOperate.Input α S)

def environment (names : String → Value α) : Model α := ⟨names,fun _ _ => True⟩

def context (pow : Powers α) (names : String → Value α) (i : Nat) (a : Call α) : Context α :=
  ⟨pow,registers i,environment names,a⟩

def visit (pow : Powers α) (cmp : HayateRustComparators.Operations α)
    (names : String → Value α) (input : Inputs α S) (path : List Nat)
    (i : Nat) (a : Call α) (x : S) : Option (Log α S × S) :=
  navigate cmp (methods i) (context pow names i a) (HayateRustSource.tags i) (producers i)
    (input.frames path) 1 (input.initialTags path) (HayateRustFrozen.initial (registers i) a) x

/-- External calls are interpreted in their owning frame. A failing
poll supplies no successful subcall. Only a return through block zero
can produce a completed list of calls at the current depth. -/
def check (pow : Powers α) (cmp : HayateRustComparators.Operations α)
    (names : String → Value α) (rule : Rule α S) (input : Inputs α S) :
    Nat → List Nat → Target → Span α S → Bool
  | 0,_,_,_ => false
  | _+1,_,.foreign _,_ => true
  | n+1,path,.body i,v =>
    match visit pow cmp names input path i v.call v.start with
    | none => false
    | some (xs,y) =>
      if y = v.stop ∧ rule i v.call v.start y (events xs) then
        xs.zipIdx.all fun
          | (.call ref true u,j) =>
            check pow cmp names rule input n (j :: path) ((methods i).sites ref.letter).target u
          | _ => true
      else false

variable {input : Inputs α S} {path : List Nat} {target : Target} {v : Span α S}

theorem nested (gp : HayateRustMarshal.Respects g pow)
    (h : check pow cmp names rule input depth path target v = true) :
    ExecutesWith g cmp (environment names) rule depth target v.call v.start v.stop := by
  induction depth generalizing path target v with
  | zero => cases h
  | succ n ih =>
    cases target with
    | foreign => trivial
    | body i =>
      rw [check] at h
      split at h
      · cases h
      · rename_i xs y run
        split at h
        · rename_i condition
          obtain ⟨rfl,sem⟩ := condition
          refine ⟨trivial,input.initialTags path,xs,navigated (q := context pow names i v.call)
            (us := input.frames path) gp run ?_,sem⟩
          intro ref u mem
          obtain ⟨j,bound,used⟩ := List.mem_iff_getElem.mp mem
          have zipped : (Tick.call ref true u,j) ∈ xs.zipIdx :=
            List.mem_iff_getElem.mpr ⟨j,by simpa using bound,by simp [used]⟩
          have present := List.all_eq_true.mp h _ zipped
          exact ih present
        · cases h
/-- Evaluate the selected entry and all its monitored, successful
descendants. A normal result contains only the final state. The frame
rule may use logical equality on values with functions. -/
def run (pow : Powers α) (cmp : HayateRustComparators.Operations α)
    (names : String → Value α) (rule : Rule α S) (input : Inputs α S)
    (depth i : Nat) (a : Call α) (x : S) : Option S := do
  let (_,y) ← visit pow cmp names input [] i a x
  if check pow cmp names rule input depth [] (.body i) ⟨a,x,y⟩ then return y
  else none

theorem returned (gp : HayateRustMarshal.Respects g pow)
    (h : run pow cmp names rule input depth i a x = some y) :
    ReturnsWith g cmp (environment names) rule i a x y := by
  obtain ⟨⟨ts,z⟩,_,hit⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hit
  split at hit
  · rename_i success
    cases hit
    exact ⟨depth,nested gp success⟩
  · cases hit
end
end FormalProof4FHE.HasteBoots.HayateRustEntrypoint
