module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcConditions

@[expose] public section
/-!
# Execute selected operations directly from source expressions and storage markers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOperations

open HayateRustUllbc HayateRustSource
open HayateRustUllbcProjection (Hook Layout statements lower assignment)
open HayateRustUllbcAlignment (Aligned)
open HayateRustUllbcConditions (source control source_number source_mem find_control absent)
open HayateRustUllbcWords (kept steps formula)
open HayateRustMir (Block Statement)
open HayateRustWordSites (expression)
open HayateRustSource.Words (writes Expr)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : BasicBlock} {b : Block} {xs : List Step}
    {e : Expr} {abi : Layout} {hook : Hook}
def localSlot : Step → Option Nat
  | .live s => some s
  | _ => none

def storage : Statement → Option Nat
  | .live s => some s
  | _ => none

theorem assigned (abi : Layout) (hook : Hook) (last : Bool) (dst : Place) (v : Value) :
    storage (assignment abi hook last dst v) = none := by
  unfold assignment
  dsimp only
  split <;> repeat' first | rfl | split

theorem slots (abi : Layout) (hook : Hook) (xs : List Step) :
    (statements abi hook xs).map storage = (xs.filter kept).map localSlot := by
  induction xs with
  | nil => rfl
  | cons st rest ih =>
    cases st <;> simp only [statements,lower,List.filter_cons,kept,ite_true,
      Bool.false_eq_true,ite_false,List.map_cons,assigned,localSlot,ih] <;> rfl

theorem length (h : Aligned i bb b) : (steps bb).length = b.statements.length := by
  have eq := congrArg List.length (slots releaseLayout (siteHooks i bb.number) bb.body)
  rw [HayateRustUllbcAlignment.body h,List.length_map,List.length_map] at eq
  exact eq.symm

theorem allocated (h : Aligned i bb b) (k : Nat) :
    (steps bb)[k]?.bind localSlot = b.statements[k]?.bind storage := by
  have eq := congrArg (fun ys => ys[k]?) (slots releaseLayout (siteHooks i bb.number) bb.body)
  rw [HayateRustUllbcAlignment.body h,List.getElem?_map,List.getElem?_map] at eq
  unfold steps
  cases ha : (bb.body.filter kept)[k]? <;> cases hb : b.statements[k]? <;>
    rw [ha,hb] at eq <;> exact congrArg Option.join eq.symm
/-- The policy selects a position, never a value or expression.
    Read literals and arithmetic operators from the source body. -/
def selected (i j k : Nat) : Bool :=
  ((writes i j).find? (fun w => w.ordinal == k)).isSome

def operation (i : Nat) (bb : BasicBlock) (k : Nat) : Option Expr :=
  if selected i bb.number k then (formula bb k).map Prod.snd
  else if ((steps bb)[k]?.bind localSlot).isSome then some (.constant 0)
  else none

def projected (i : Nat) (b : Block) (k : Nat) : Option Expr :=
  match expression i b.number k with
  | some e => some e
  | none =>
    match b.statements[k]? with
    | some (.live _) => some (.constant 0)
    | _ => none

theorem is_selected (i j k : Nat) : selected i j k = (expression i j k).isSome := by
  unfold selected expression
  rw [Option.isSome_map]

theorem same (top : i < count) (hit : bb ∈ (sourceBody i).blocks) (h : Aligned i bb b)
    (k : Nat) : operation i bb k = projected i b k := by
  unfold operation projected
  rw [is_selected,← HayateRustUllbcAlignment.number h, allocated h]
  cases site : expression i bb.number k with
  | some e =>
    obtain ⟨d,equation⟩ := HayateRustUllbcWords.expression_at top hit site
    simp only [Option.isSome_some,ite_true,equation,Option.map_some]
  | none =>
    cases b.statements[k]? with
    | none => rfl
    | some st => cases st <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOperations
