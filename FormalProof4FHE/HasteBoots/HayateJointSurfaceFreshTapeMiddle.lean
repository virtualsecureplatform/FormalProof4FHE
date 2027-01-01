module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeRecord

@[expose] public section
/-! Build the middle of a transcript from the shared product and the individual lookup call. -/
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
structure RoleTokens.Check (p : RoleTokens) (title key : String) (k n : Nat)
    (head data : Bytes) (body : List Token) : Prop where
  header : Caller.Messages.HeaderBlock title key head p.header
  pre : Caller.Messages.Gap key p.pre
  shared : marks key p.shared = frontMarks k n
  mid : Caller.Messages.Gap key p.mid
  lookup : ∃ flat sources, p.lookup = Caller.Messages.linked data flat body sources
  extra : Caller.Messages.Gap key p.extra

def RoleTokens.rest (p : RoleTokens) :=
  p.pre ++ (p.shared ++ (p.mid ++ (p.lookup ++
    (p.extra ++ (p.lead ++ (p.turn ++ p.tail))))))

theorem RoleTokens.Check.opening (h : parts.Check title key k n head data body) :
    Caller.Messages.StartsWithHeader title key head parts.all (parts.digits ++ parts.rest) :=
  ⟨parts.header,h.header,rfl⟩

theorem RoleTokens.Check.middle (h : parts.Check title key k n head data body) :
    Middle key k n parts.rest parts.shared data body
      (parts.lead ++ (parts.turn ++ parts.tail)) := by
  obtain ⟨flat,sources,eq⟩ := h.lookup
  refine ⟨parts.pre,parts.mid,flat,sources,parts.extra,?_,h.pre,h.shared,h.mid,h.extra⟩
  rw [RoleTokens.rest,eq]

theorem RoleTokens.Check.fused (h : parts.Check (HayateParentBytes.name .fused k)
    (secondary .fused k) k 17 head data body) (empty : parts.digits = [])
    (late : parts.lead ++ parts.turn = turnList lead turn)
    (gates : Turns (secondary .fused k) lead turn 18 17)
    (quiet : marks (secondary .fused k) parts.tail = []) :
    FusedOrder parts.all head parts.shared data body lead turn := by
  refine ⟨parts.rest,parts.tail,?_,?_,gates,quiet⟩
  · simpa only [empty,List.nil_append] using h.opening
  rw [←late,List.append_assoc]
  exact h.middle

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
