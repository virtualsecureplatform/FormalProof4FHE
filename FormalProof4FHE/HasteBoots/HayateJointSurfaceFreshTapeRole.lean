module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeReach

@[expose] public section
/-! Recover an opening's exact token list from the events of the enclosing role. -/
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
theorem role_clock (which : roleAt n i) :
    indexedFrame i = true ∧ firstIndex i = n ∧ 0 < (traffic (.body i)).ports := by
  rcases which with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> decide

def frameEvents (point : Decode α (State α T)) (i : Nat) (a : Call α)
    (path : List (Passage (State α T))) :=
  events (journal i (markAt point i a) path)

theorem role_tape
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (empty : portsOf input.start = []) (initial : written input.start = Erasure.Tape.empty)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth i start mem xs post ans stop a path)
    (which : roleAt n i) :
    let logs := frameEvents (decode table point) i a path
    Follows (library i).plan logs ∧ Across start logs stop ∧
    (written input.stop).closed[n]?.getD [] =
      (written start).pending ++ segmentTokens n logs := by
  obtain ⟨index,number,positive⟩ := role_clock which
  obtain ⟨reach,frame,ret,trace⟩ := visit
  obtain ⟨before,after⟩ := tape_reach boundary ok routing reach
  have aligned : InStep input.start := by
    have zero := congrArg List.length empty
    simp only [portsOf,List.length_map,List.length_nil] at zero
    unfold InStep
    rw [initial,zero]
    rfl
  have now := (before.aligned aligned).trans
    ((reached_index boundary ok routing empty reach index).trans number)
  have closed := (raw_tree boundary ok routing frame ret point a).sync.closed
  have past : n < (written stop).closed.length := by rw [closed,now];omega
  have order := raw_order boundary frame ret trace (markAt (decode table point) i a) ⟨a,start,start⟩
  have across := raw_across boundary frame.top trace (decode table point) a
  refine ⟨order,across,?_⟩
  have issued := emits_across (n := n) across
    (fun q h => (event_tree boundary ok routing frame ret trace h).emits n)
  rw [←session_closed (lt_of_lt_of_le past after.length),after.past _ past,issued]
  simp only [session,now,ite_true,frameEvents]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
