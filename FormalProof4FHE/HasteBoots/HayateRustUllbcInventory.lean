module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcInput
public import FormalProof4FHE.HasteBoots.HayateRustWordInventory

@[expose] public section
/-!
# Every live scalar input has a typed source computation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcInventory

open HayateRustUllbcInput (Input plan)
open HayateRustSource (methods count)
open HayateRustUllbcConditions (source)
open HayateRustWordInventory (rows)
open HayateRustMir (Block)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


def fromSite (i j k : Nat) := (source i j).bind (fun raw => plan i raw k)

/-- Use the already certified liveness scan. No list of selected
    positions is supplied to the checker. -/
def block (i : Nat) (bb : Block) :=
  ((rows i bb).filter Prod.snd).map (fun item => fromSite i bb.number item.1)

def positions : List (Option Input) :=
  (List.range count).flatMap fun i => (methods i).blocks.flatMap (block i)

def assignment : Option Input → Bool
  | some (.read _) | some (.discriminant _) | some (.tag _) |
    some (.cast32 _) | some (.cast64 _) | some (.binary ..) => true
  | _ => false

def builtin : Option Input → Bool
  | some (.unary ..) | some (.saturatingSub ..) => true
  | _ => false

def external : Option Input → Bool
  | some (.external _) => true
  | _ => false

def census :=
  (positions.countP Option.isNone, positions.countP assignment,
    positions.countP builtin, positions.countP external)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 150000 in
theorem verified : census = (0,309,263,394) := by decide +kernel
theorem covers {i k : Nat} {bb : Block} (top : i < count)
    (hit : bb ∈ (methods i).blocks) (need : (k,true) ∈ rows i bb) :
    ∃ input, fromSite i bb.number k = some input := by
  have p : fromSite i bb.number k ∈ positions := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr top,List.mem_flatMap.mpr ⟨bb,hit,List.mem_map.mpr
      ⟨(k,true),List.mem_filter.mpr ⟨need,rfl⟩,rfl⟩⟩⟩
  have zero : positions.countP Option.isNone = 0 := congrArg Prod.fst verified
  have h := List.countP_eq_zero.mp zero _ p
  cases e : fromSite i bb.number k with
  | some data => exact ⟨data,rfl⟩
  | none => rw [e] at h; exact (h rfl).elim
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcInventory
