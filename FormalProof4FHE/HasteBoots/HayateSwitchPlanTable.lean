module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNew
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePlanTable
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.ConcreteNTTGoldCache

@[expose] public section
/-! Run ConcreteTable::new and its setup wrappers, including the extracted
prime64 plan constructor and root accessor. Distinguish a stopped execution
from an ordinary Rust error return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Plans
open NativeFields
open ConcreteNTTLimbArithmetic (Limb)
open ConcreteNTTGoldPlan (Plan)
open ConcreteNTTGoldTable (Table newTable)
open ConcreteNTTGoldCache (State getRoot getTable)
open ConcreteNTTCacheLookup (lookup)
open Source.Code (Entry Path Total)

inductive Data where
  | plan (p : Plan)
  | store
  | roots
  | tables

abbrev V := Cell Data
abbrev Action := ℕ → List V → Option V

def ok (v : V) : V := .data 0 (fun i => if i = 0 then v else .empty)
def err (v : V) : V := .present v
def planError : V := .data 3 (fun _ => .empty)
def plan (p : Plan) : V := .custom (.plan p)
def table (t : Table) : V := .pair (.word t.root.val) (plan t.plan)

def unpack (v : V) : Option Table := do
  let .word x := v.field 0 | none
  let .custom (.plan p) := v.field 1 | none
  pure ⟨Words.word x,p⟩

theorem unpack_table (t : Table) : unpack (table t) = some t := by
  change some (ConcreteNTTGoldTable.Table.mk (Words.word t.root.val) t.plan) = _
  rw [Words.word_val]

def checked (v : V) : Option V :=
  match v with
  | .data 0 f => (unpack (f 0)).map (ok ∘ table)
  | .data 1 f => some (err (f 0))
  | _ => none

def branch : V → Option V
  | .data 0 f => some (ok (f 0))
  | .data 1 f => some (err (err (f 0)))
  | _ => none

def wrapPlan : Option Plan → V
  | some p => .present (plan p)
  | none => .absent

def attempt (n : ℕ) : Option V := (Build.NewPlan.attempt n).map wrapPlan

def readRoot (p : Plan) : Option V := do
  let .word x ← Build.root p | none
  pure (.word x)

theorem readRoot_eq (p : Plan) : readRoot p = some (.word p.root.val) := by
  rw [readRoot,Build.root_eq]
  rfl

def constants : Bank Data
  | 2 => .word goldilocksModulus
  | 53 => .custom .roots
  | 54 => .custom .tables
  | _ => .empty

def newCalls (native : ℕ → Option V) : Action
  | 254,[.word n,.word p] => if p = goldilocksModulus then native n else none
  | 255,[.data 0 _,e] => some (err e)
  | 255,[.data 1 f,_] => some (ok (f 0))
  | 256,[v] => branch v
  | 257,[.data 1 f] => some (err (f 0))
  | 258,[.custom (.plan p)] => readRoot p
  | 92,[.word x] => some (.word (Words.make x))
  | _,_ => none

def createVM (native : ℕ → Option V) : Machine Data Unit :=
  ⟨constants,fun id xs m => (newCalls native id xs).map (·,m)⟩

def create (d : ℕ) := (Code.evaluate (createVM attempt) Code.planNew 9 [.word d]).bind checked

def wrapped (d : ℕ) := (1 <<< (d % 64)) % 2^64

theorem size_eq {d : ℕ} (hd : d < 64) : wrapped d = 2^d := by
  rw [wrapped,Nat.mod_eq_of_lt hd,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by decide) hd

def result : ConcreteNTTGoldTable.Outcome → Option V
  | .created t => some (ok (table t))
  | .tableError => some (err planError)
  | _ => none

attribute [local irreducible] ConcreteNTTGoldPlan.goldilocks

theorem create_eq {d : ℕ} (hd : d < 64) : create d = result (newTable d) := by
  let vm := createVM attempt
  let m := Code.before vm Code.planNew 0 [.word d] ()
  have step : Code.invoke vm Code.planNew 1 [.word d] () =
      Code.resume 5 2 ((attempt (wrapped d)).map (·,m)) := rfl
  rw [size_eq hd,attempt,Build.NewPlan.attempt_eq d hd] at step
  rw [create,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 8,step,newTable]
  cases h : ConcreteNTTGoldPlan.goldilocks d with
  | constructed p =>
    change some (ok (table ⟨Words.word p.root.val,p⟩)) = _
    rw [Words.word_val]
    rfl
  | rejected => rfl
  | assertionFailure => rfl
  | indexFailure => rfl

def wrap : Action
  | 227,[.word d] => create d
  | _,_ => none

def generate (d : ℕ) :=
  Code.evaluate (Code.plain wrap) Code.planGenerate 2 [.word d]

theorem generate_eq {d : ℕ} (hd : d < 64) :
    generate d = result (newTable d) := by
  let vm := Code.plain wrap
  let m := Code.before vm Code.planGenerate 0 [.word d] ()
  have step : Code.invoke vm Code.planGenerate 1 [.word d] () =
      Code.resume 0 2 ((create d).map (·,m)) := rfl
  rw [generate,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,step,create_eq hd]
  cases result (newTable d) <;> rfl

def rootOf (v : V) := Code.evaluate (Code.plain fun _ _ => none) Code.planRoot 1 [v]

theorem rootOf_table (t : Table) : rootOf (table t) = some (.word t.root.val) := rfl

end Plans
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
