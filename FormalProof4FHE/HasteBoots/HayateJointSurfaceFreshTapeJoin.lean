module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeSections

@[expose] public section
/-! Recombine the recorded calls without discarding or reordering intervening operations. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
variable {ids : List Nat} {plan : HayateRustFlow.Plan} {stage : Stage}
    {v : HayateRustEntry.Entry} {b : Bool}
def Cut.before (n : Nat) (c : Cut α T) := segmentTokens n c.gap
def Cut.tokens (n : Nat) (c : Cut α T) := segmentTokens n c.hit.toList
def Cut.after (n : Nat) (c : Cut α T) := segmentTokens n c.rest

def Cut.join (n : Nat) (c : Cut α T) (tail : List Token) :=
  c.before n ++ (c.tokens n ++ tail)

def Sections.join (n : Nat) (s : Sections α T) :=
  s.header.join n (s.known.join n (s.weights.join n (
  s.product.join n (s.lookup.join n (
  s.accumulator.join n (s.last.join n (s.last.after n)))))))

theorem join_cut (l n : Nat) (es : List (Line α (State α T))) :
    (cutCall l es).join n (segmentTokens n (cutCall l es).rest) = segmentTokens n es :=
  (split_call n l es).symm

theorem join_sections (r : RoleSites) (n : Nat) (es : List (Line α (State α T))) :
    (sections r es).join n = segmentTokens n es := by
  unfold Sections.join sections Cut.after
  dsimp only
  rw [join_cut r.last]
  rw [join_cut r.accumulator]
  rw [join_cut r.lookup]
  rw [join_cut r.product]
  rw [join_cut r.weights]
  rw [join_cut r.known]
  exact join_cut r.header n es

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
