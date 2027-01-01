module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeMiddle

@[expose] public section
/-! Finish the prefixed and switching transcript orders at the recorded final calls. -/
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
    {device : Imports (Base T)} {table : Router α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
variable {ids : List Nat} {plan : HayateRustFlow.Plan} {stage : Stage}
    {v : HayateRustEntry.Entry} {b : Bool}
open HayateRustVerifiers (role)
variable {parts : RoleTokens} {pieces : Sections α T}
open Wire (Bytes)
open NativeTranscript (utf8)
open Caller.Messages (marks frontMarks packetMarks Middle Turns turnList FusedOrder PrefixOrder KeyOrder)
open HayateRustSeries (flatten)
open HayateParentBytes (secondary)
open HayateLocations (Version)
variable {ver : Version} {title key : String} {head data : Bytes}
    {body : List Token} {digits lead turn : Fin k → List Token} {bits : Nat}
theorem RoleTokens.Check.prefixed (h : parts.Check (HayateParentBytes.name .prefixed k)
    (secondary .prefixed k) k 17 head data body)
    (empty : parts.digits = []) (front : parts.lead = [])
    (packets : marks (secondary .prefixed k) parts.turn = packetMarks (17+bits))
    (finals : marks (secondary .prefixed k) parts.tail = List.replicate 8 .draw) :
    PrefixOrder k bits parts.all head parts.shared data body parts.turn parts.tail := by
  refine ⟨parts.rest,?_,?_,packets,finals⟩
  · simpa only [empty,List.nil_append] using h.opening
  simpa only [front,List.nil_append] using h.middle

theorem RoleTokens.Check.switching (h : parts.Check (secondary ver k)
    (secondary ver k) k 7 head data body)
    (chunks : parts.digits = flatten digits)
    (counts : ∀ i, marks (secondary ver k) (digits i) = List.replicate 8 .draw)
    (front : parts.lead = []) (late : parts.turn = turnList lead turn)
    (gates : Turns (secondary ver k) lead turn 0 7)
    (quiet : marks (secondary ver k) parts.tail = []) :
    KeyOrder ver parts.all head digits parts.shared data body lead turn := by
  refine ⟨parts.rest,parts.tail,?_,counts,?_,gates,quiet⟩
  · simpa only [chunks] using h.opening
  simpa only [front,List.nil_append,late] using h.middle

theorem one_turn (a b : List Token) :
    turnList (fun _ : Fin 1 => a) (fun _ => b) = a ++ b := by
  simp [turnList,flatten,List.ofFn_succ]

theorem one_chunk (a : List Token) : flatten (fun _ : Fin 1 => a) = a := by
  simp [flatten,List.ofFn_succ]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
