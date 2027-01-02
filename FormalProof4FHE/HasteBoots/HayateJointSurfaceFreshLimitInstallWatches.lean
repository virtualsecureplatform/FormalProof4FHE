module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallBasis

@[expose] public section
/-! At each stacked digest site, intersect the live caller-local and row allocation guards. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}

inductive CostWatch where
  | localSlots (keep : List Nat)
  | row (d : Nat) (keep : List Nat)

def CostWatch.allows (m : Heap) (args : List Datum) (change : Change) : CostWatch → Bool
  | .localSlots keep => allowedWrite false keep m args change
  | .row d keep => rowWrite keep d m args change

def wrapperWatches (b : Bool) (j : Nat) : List (Bool × CostWatch) :=
  [(digitPrefix.contains j,.localSlots [2]),(j == 30,.localSlots (slotShield b)),
   ((slotInterval b).contains j,.row (rowSlot (stackFrame b)) (slotShield b)),
   -- The scalar matrices must survive the final gate-table transcript write.
   (j == stackPC b 189,.localSlots [stackReg b 204])]

/-- Borrowed inputs and derived helper, registry and slice slots live until the
    stacked lookup call. A method result is written separately from its effects. -/
def stackParameters := [2,3,4,5,6,8,10,21,25,44,45,48,57,58,61]

/-- Keep the helper and request roots separate from the mutable transcript.
    All issue-loop transcript updates happen inside the checked bind call. -/
def flightSlots := [1,2,4]
def issueKeep := [1,2,4,5,6,7,9,12,22,23,26,27,28,30,55]
def bindKeep := [3,17,27]

/-- Locals carried from the translated layer return across source validation.
    The iterator and predicate may still update their own local state. -/
def leafKeep := [1,3,5,6,7,8,27,74,75,88,128,208,209,210]

def leafCheckSites : List Nat :=
  [136,141,146,150,153,155,156,157,158,159,160,161,164,167,170,173,176,180,186,
   192,197,198,200,201,203,206,211]

/-- State carried across appending the source table, finishing the child
    transcript and reading the representative list. -/
def selectionKeep := [1,3,6,7,88,208,209,268]
def selectionSites : List Nat := [221,223,228,229]

def costWatches (i j : Nat) : List (Bool × CostWatch) :=
  match i with
  | 14 => wrapperWatches true j
  | 16 => wrapperWatches false j
  | 22 => [(slotPrior.contains j,.localSlots [4]),((rowPrior 22).contains j,.localSlots [5]),
           ((rowPrior 22).contains j,.localSlots stackParameters)]
  | 23 => [(leafCheckSites.contains j,.localSlots leafKeep),
           (selectionSites.contains j,.localSlots selectionKeep)]
  | 24 => [((0 :: requestPrelude).contains j,.localSlots [11]),
           (requestChecks.contains j,.row 6 [6,8,27]),(usedSites.contains j,.row 6 usedKeep),
           (leafCheckSites.contains j,.localSlots leafKeep),
           (selectionSites.contains j,.localSlots selectionKeep)]
  | 62 => [(DigestIter.slots.active j,.localSlots [8]),(j == 0,.localSlots [2]),
           (vectorPass j,.localSlots [3]),(j == 19,.localSlots [3,34])]
  | 66 | 76 => [(preflightPath.contains j,.row 4 [1,4]),
      (preflightPath.contains j,.row 4 flightSlots),(preflightPath.contains j,.row 2 flightSlots)]
  | 77 => [(DigestIter.used.active j,.localSlots [10]),(j == 0,.localSlots [1])]
  | 80 | 86 => [(issueActive j,.localSlots issueSlots),(true,.localSlots issueKeep)]
  | 87 | 90 => [(contextPrior.contains j,.localSlots [4]),(true,.row 3 bindKeep)]
  | 91 => [(DigestIter.contexts.active j,.localSlots [7]),(j == 0 || j == 2,.localSlots [1])]
  | _ => []

def costWrites (i j : Nat) (mem : Heap) (req : Request) (ans : Reply) :=
  ans.changes.all fun change => (costWatches i j).all fun watch =>
    !watch.1 || watch.2.allows mem req.values change

theorem cost_allows {watch : CostWatch} (ok : costWrites i j mem req ans = true)
    (active : (true,watch) ∈ costWatches i j) (inside : ch ∈ ans.changes) :
    watch.allows mem req.values ch = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp ok ch inside) _ active

theorem wrapper_watches (b : Bool) (j : Nat) :
    costWatches (stackFrame b) j = wrapperWatches b j := by cases b <;> rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
