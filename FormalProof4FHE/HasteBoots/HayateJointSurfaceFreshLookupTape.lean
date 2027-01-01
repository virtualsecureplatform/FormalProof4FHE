module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupCuts

@[expose] public section
/-! Expose the exact method bodies separately from the parent and child binding messages. -/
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
open Caller.Messages (turnList)
variable {frames : Fin total → Window} {raw : RoleTokens}
    {span : HayateRustRun.Span α (State α T)}
variable {r : GateWindows total}
structure LookupTape where
  beginChild : List Token
  beforeRequests : List Token
  requests : List Token
  beforeTop : List Token
  top : List Token
  layers : List Token
  sources : List Token
  beforeClose : List Token
  close : List Token

def LookupTape.all (t : LookupTape) :=
  t.beginChild ++ (t.beforeRequests ++ (t.requests ++ (t.beforeTop ++
    (t.top ++ (t.layers ++ (t.sources ++ (t.beforeClose ++ t.close)))))))

def LookupCuts.tape (n : Nat) (s : LookupCuts α T) : LookupTape :=
  ⟨s.fork.tokens n,s.products.before n,s.products.tokens n,s.top.before n,s.top.tokens n,
    s.sources.before n,s.sources.tokens n,s.finish.before n,s.finish.tokens n⟩

def LookupCuts.window (n : Nat) (s : LookupCuts α T) : Window :=
  ⟨s.fork.before n,(s.tape n).all,s.finish.after n⟩

theorem LookupCuts.all (n : Nat) (s : LookupCuts α T) :
    (s.window n).all = s.join n := by
  simp only [window,Window.all,tape,LookupTape.all,join,Cut.join,List.append_assoc]

open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {words : LookupTape} {data : Bytes}

structure LookupTape.Linked (t : LookupTape) (data : Bytes) : Prop where
  publish : ∃ flat, t.beginChild = Caller.Messages.enter data flat
  requests : t.beforeRequests = []
  tree : t.beforeTop = []
  terminal : ∃ values, t.sources = [.append (utf8 sourceName) values]
  endStep : t.beforeClose = []
  done : t.close = [.snapshot true,.finish]

theorem LookupTape.Linked.join (steps : words.Linked data) :
    ∃ flat values, words.all = Caller.Messages.linked data flat
      (words.requests ++ (words.top ++ words.layers)) values := by
  obtain ⟨⟨flat,opened⟩,before,tree,⟨values,terminal⟩,last,done⟩ := steps
  refine ⟨flat,values,?_⟩
  simp only [LookupTape.all,opened,before,tree,terminal,last,done,Caller.Messages.linked,
    Caller.Messages.closing,
    List.nil_append,List.append_assoc,List.singleton_append]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
