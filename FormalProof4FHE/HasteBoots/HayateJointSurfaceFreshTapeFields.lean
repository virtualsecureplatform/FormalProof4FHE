module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeJoin

@[expose] public section
/-! Separate header, shared product, lookup and late operations on each role. -/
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
/-- The header includes the initial pending prefix. A role with no input
challenge or no separate accumulator has an empty corresponding field. -/
structure RoleTokens where
  header : List Token
  digits : List Token
  pre : List Token
  shared : List Token
  mid : List Token
  lookup : List Token
  extra : List Token
  lead : List Token
  turn : List Token
  tail : List Token

def RoleTokens.all (p : RoleTokens) :=
  p.header ++ (p.digits ++ (p.pre ++ (p.shared ++ (p.mid ++ (p.lookup ++
    (p.extra ++ (p.lead ++ (p.turn ++ p.tail))))))))

def Sections.tokens (n : Nat) (prior : List Token) (s : Sections α T) : RoleTokens where
  header := prior ++ (s.header.before n ++ s.header.tokens n)
  digits := s.known.before n ++ s.known.tokens n
  pre := s.weights.before n ++ if s.weights.hit.isSome then [] else s.product.before n
  shared := s.weights.tokens n ++
    ((if s.weights.hit.isSome then s.product.before n else []) ++ s.product.tokens n)
  mid := s.lookup.before n
  lookup := s.lookup.tokens n
  extra := s.accumulator.before n ++ if s.accumulator.hit.isSome then [] else s.last.before n
  lead := s.accumulator.tokens n ++ if s.accumulator.hit.isSome then s.last.before n else []
  turn := s.last.tokens n
  tail := s.last.after n

theorem sections_all (n : Nat) (prior : List Token) (s : Sections α T) :
    (s.tokens n prior).all = prior ++ s.join n := by
  cases h : s.weights.hit <;> cases g : s.accumulator.hit <;>
    simp [Sections.tokens,RoleTokens.all,Sections.join,Cut.join,Cut.tokens,h,g,
      segmentTokens,List.append_assoc]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
