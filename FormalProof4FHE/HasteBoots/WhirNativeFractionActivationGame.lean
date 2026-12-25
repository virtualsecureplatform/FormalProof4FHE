module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyJoint
public import FormalProof4FHE.HasteBoots.WhirConcreteV13RustCost

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGame
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirDynamicScript (Salt Slot Bank Reply coins banks dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean)
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- A countable observation. The observer can be chosen using all
public replies so far. It need only have measurable fibers. -/
structure View (X : Type) [MeasurableSpace X] where
  read : X → Reply
  seen : Seen read

/-- A failure envelope chosen before learning the fresh salt.
The same single-slot bound is required at every salt. -/
structure Hazard where
  failed : Salt → Set Tape
  visible : ∀ s, MeasurableSet (failed s)
  rate : ∀ s, (law.prod law) (failed s) ≤ 1 / 2^128

/-- A reveal may use the entire previously activated slot. For an
unopened slot, the only permitted information is a raw probe at
an explicitly chosen salt. External data uses the independent tape. -/
inductive Schedule (n : ℕ) where
  | done
  | external (q : View World) (k : Reply → Schedule n)
  | reveal (j : Fin n) (q : View Slot) (k : Reply → Schedule n)
  | probe (j : Fin n) (s : Salt) (q : View Tape) (k : Reply → Schedule n)
  | activate (j : Fin n) (h : Hazard) (next : Schedule n)

inductive Outcome where
  | untouched
  | guessed
  | good
  | missed
  deriving DecidableEq

instance : Countable Outcome := by
  let tag : Outcome → ℕ
    | .untouched => 0
    | .guessed => 1
    | .good => 2
    | .missed => 3
  have inj : Function.Injective tag := by
    intro x y h
    cases x <;> cases y <;> simp [tag] at *
  exact inj.countable

def Outcome.count : Outcome → ℕ
  | .good | .missed => 1
  | _ => 0

def Outcome.alarm : Outcome → Prop
  | .guessed | .missed => True
  | _ => False

def assess (h : Hazard) (x : Slot) :=
  if x.2 x.1 ∈ h.failed x.1 then Outcome.missed else Outcome.good

variable (u : World) (z : Realization n) (i : Fin n)

/-- Only the prefix up to the first activation matters for each index.
Opening an unactivated slot directly gives up coverage of that index.
Every raw probe and every activation consumes one ticket. -/
def scan : Schedule n → ℕ → Outcome
  | .done,_ => .untouched
  | .external q k,w => scan (k (q.read u)) w
  | .reveal j q k,w =>
    if j = i then .untouched else scan (k (q.read (z j))) w
  | .probe ..,0 | .activate ..,0 => .untouched
  | .probe j s q k,w+1 =>
    if j = i ∧ s = (z i).1 then .guessed else scan (k (q.read ((z j).2 s))) w
  | .activate j h next,w+1 =>
    if j = i then assess h (z i) else scan next w

def alert (g : Schedule n) (w : ℕ) := (scan u z i g w).alarm

def alarm (g : Schedule n) (w : ℕ) :=
  {x : World × Realization n | ∃ k, alert x.1 x.2 k g w}

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationGame
