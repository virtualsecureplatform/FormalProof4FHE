module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceTerminal

@[expose] public section
/-! Keep binding and terminal messages around the zero-reader boundaries without changing the transcript. -/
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
open HayateRustSeries (flatten)
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
def directTrack : (b : Bool) → Descent (directParent b) 25
  | true => .next .hadamard (.next .relation (.self 25))
  | false => .next .relation (.self 25)

def monoTrack : Descent 11 25 := .next .monomial (.self 25)

def prefixTrack : Descent 12 25 := .next .prefixProduct (.self 25)

def inputTrack : Descent 59 51 := .next .knownInput (.self 51)

def cyclicTrack : Descent 10 51 := .next .bind (.next .accPoint (.self 51))

def RoleTokens.productAt (parts : RoleTokens) (z : Window) : RoleTokens :=
  { parts with pre := parts.pre ++ z.before, shared := z.body, mid := z.after ++ parts.mid }

def RoleTokens.monoAt (parts : RoleTokens) (z : Window) : RoleTokens :=
  { parts with lead := parts.lead ++ z.before, turn := z.body, tail := z.after ++ parts.tail }

def RoleTokens.prefixAt (parts : RoleTokens) (z : Window) : RoleTokens :=
  { parts with extra := parts.extra ++ z.before, turn := z.body, tail := z.after ++ parts.tail }

theorem RoleTokens.product_all (read : parts.shared = sectionAt.all) :
    (parts.productAt sectionAt).all = parts.all := by
  simp only [productAt,all,read,Window.all,List.append_assoc]

theorem RoleTokens.mono_all (read : parts.turn = sectionAt.all) :
    (parts.monoAt sectionAt).all = parts.all := by
  simp only [monoAt,all,read,Window.all,List.append_assoc]

theorem RoleTokens.prefix_all (empty : parts.lead = []) (read : parts.turn = sectionAt.all) :
    (parts.prefixAt sectionAt).all = parts.all := by
  simp only [prefixAt,all,read,Window.all,empty,List.nil_append,List.append_assoc]

def HasReader (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (track : Descent i j)
    (us : List Token) (z : Window) :=
  us = z.all ∧ Descent.Reached machine point input n track z

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
