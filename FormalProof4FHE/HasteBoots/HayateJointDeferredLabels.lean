module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredMode

@[expose] public section
/-! Normalize the two sparse-table challenge labels to their
exact bytes in the extracted instructions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Deferred

def label (name : String) : Cell X :=
  (ofList (fun c : Char => Cell.word c.toNat) name.toList).cell

def plainLabel := "WHIR plain sparse BatchFold table v1"
def liftLabel := "LiftWHIR sparse BatchFold row v1"

theorem literal (name : String) (g b : Bank X) :
    Bank.expression g b (.aggregate (.array 1549 name.toList.length)
      (name.toList.map fun c => .lit (.uint .u8 c.toNat) 1549)) = label name := by
  simp only [Bank.expression,label,ofList,Slice.cell,List.getElem?_map,Option.map_map]
  rfl

theorem check_plain (srv : Service X H) (s : Site X H) (b : Bank X) :
    ((program srv).before s b 0 64).slots 81 = label plainLabel := by
  let m := (program srv).atSite s b 0
  let base := ((m.slots.put 78 .empty).put 76 .empty).put 77 .empty
  let bank := ((((base.put 79 .empty).put 80 .empty).put 80 (.ptr 12)).put 81 .empty)
  let old := ((bank.put 82 .empty).put 83 .empty).put 316 .empty
  exact literal plainLabel srv.global old

theorem check_lift (srv : Service X H) (s : Site X H) (b : Bank X) :
    ((program srv).before s b 0 91).slots 144 = label liftLabel := by
  let m := (program srv).atSite s b 0
  let base := [138,135,134,133,131,141,139,136,132,142,143].foldl (fun bank i =>
    bank.put i .empty) m.slots
  let bank := base.put 143 (.ptr 12)
  let old := [144,145,146,318].foldl (fun bank i => bank.put i .empty) bank
  exact literal liftLabel srv.global old

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
