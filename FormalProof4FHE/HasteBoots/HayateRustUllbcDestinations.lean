module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBlock

@[expose] public section
/-!
# Align the base slot of every local write with its verifier instruction
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDestinations

open HayateRustUllbc HayateRustUllbcHeap HayateRustUllbcPhases
open HayateRustUllbcProjection (assignment statements terminator lower Hook Layout)
open HayateRustUllbcSchedule (schedule Group)
open HayateRustSource (releaseLayout siteHooks)
open HayateRustUllbcWords (kept steps)
open HayateRustMir (Callee Instruction Statement)
open HayateRustWordFlow (calls)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i k d : Nat} {bb : BasicBlock} {inv : Invocation} {ds : List Nat}
    {label : Hook} {abi : Layout} {p : Phase}
def writes : Instruction → Option Nat
  | .put d _ | .invoke _ d .. => some d
  | _ => none

def affected : Step → Option Nat
  | .live d => some d
  | .assign dst _ => some (dst.base.getD 0)
  | _ => none

/-- The control projection tracks a base slot even for a write to
    a field. Actual scalar reads will require a direct destination. -/
def nominal (p : Phase) : Option Nat :=
  match p.action with
  | .localStep st => affected st
  | .invoke inv => some (inv.dest.base.getD 0)
  | _ => none

def direct (p : Phase) : Option Nat :=
  match p.action with
  | .localStep (.assign dst _) => dst.direct
  | .invoke inv => inv.dest.direct
  | _ => none

theorem assigned (abi : Layout) (label : Hook) (last : Bool) (dst : Place) (v : Value) :
    writes (assignment abi label last dst v).interpret = some (dst.base.getD 0) := by
  cases dst <;> try rfl
  unfold assignment
  dsimp only [Place.direct]
  repeat' first | rfl | split
theorem locals (abi : Layout) (label : Hook) (xs : List Step) :
    ((statements abi label xs).map Statement.interpret).map writes =
      (xs.filter kept).map affected := by
  induction xs with
  | nil => rfl
  | cons st rest ih =>
    cases st <;> simp only [statements,lower,List.filter_cons,kept,ite_true,
      Bool.false_eq_true,ite_false,List.map_cons,assigned,affected,ih] <;> rfl

theorem call (inv : Invocation) (ds : List Nat) (f : Callee) :
    (invocation ds inv f).map nominal =
      (f.interpret (inv.dest.base.getD 0)).map writes := by cases f <;> rfl

theorem last (i : Nat) (bb : BasicBlock) (ds : List Nat) :
    (ending i bb ds).map nominal =
      (calls (terminator releaseLayout (siteHooks i bb.number) bb.exit)).map writes := by
  unfold ending
  cases bb.exit with
  | call inv _ _ => exact call _ _ _
  | ret => cases siteHooks i bb.number <;> rfl
  | _ => rfl

theorem ordered (i : Nat) (bb : BasicBlock) :
    (phases i bb).map nominal = (instructions i bb).map writes := by
  have h := congrArg (List.map affected) (HayateRustUllbcSchedule.instructions bb.body)
  simp only [phases,instructions,List.map_append,last,locals,← h]
  rw [List.map_map,List.map_map]
  rfl
theorem offset (write : (instructions i bb)[k]? = some (.put d .any)) :
    ∃ p, (phases i bb)[k]? = some p ∧ nominal p = some d := by
  have eq := congrArg (fun xs => xs[k]?) (ordered i bb)
  simp only [List.getElem?_map,write,Option.map_some,writes] at eq
  exact Option.map_eq_some_iff.mp eq
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDestinations
