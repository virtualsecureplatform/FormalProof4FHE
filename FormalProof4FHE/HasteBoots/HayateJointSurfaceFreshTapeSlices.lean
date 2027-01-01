module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBinderLength

@[expose] public section
/-! Track a single opening's recorded operations across scripts, ports and nested Rust calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}
open HayateRustTokens (Token)
variable {us vs buf : List Token} {book : Erasure.Tape} {idx k l : Nat} {middle : State α T}
    {q : Line α (State α T)} {stream : List (Line α (State α T))}
/-- Read session n while it is live, or from its closed record after a port call.
A session that has not started has no operations. -/
def session (n : Nat) (t : Erasure.Tape) : List Token :=
  if n = t.closed.length then t.pending else t.closed[n]?.getD []

theorem session_empty (n : Nat) : session n Erasure.Tape.empty = [] := by
  simp [session,Erasure.Tape.empty]

theorem session_closed (past : n < book.closed.length) :
    session n book = book.closed[n]?.getD [] :=
  ite_eq_right (Nat.ne_of_lt past)

theorem session_enter (n : Nat) (book : Erasure.Tape) : session n book.enter = session n book := by
  rcases lt_trichotomy n book.closed.length with small | rfl | large
  · rw [session_closed (by simp [Erasure.Tape.enter];omega),session_closed small]
    simp only [Erasure.Tape.enter,List.getElem?_append_left small]
  · simp [session,Erasure.Tape.enter]
  simp [session,Erasure.Tape.enter,Ne.symm (Nat.ne_of_lt large),List.getElem?_eq_none (show book.closed.length ≤ n by omega),
    List.getElem?_eq_none (show (book.closed ++ [book.pending]).length ≤ n by simp;omega)]

theorem session_issue (n : Nat) (book : Erasure.Tape) (us : List Token) :
    session n (book.issue us) =
      session n book ++ (if n = book.closed.length then us else []) := by
  by_cases h : n = book.closed.length <;> simp [session,Erasure.Tape.issue,h]

def Emits (n : Nat) (start stop : State α T) (us : List Token) :=
  session n (written stop) = session n (written start) ++ us

theorem Emits.nil (n : Nat) (start : State α T) : Emits n start start [] := by
  simp [Emits]

theorem Emits.then_emit (first : Emits n start middle us) (later : Emits n middle stop vs) :
    Emits n start stop (us ++ vs) := by
  unfold Emits at *
  rw [later,first,List.append_assoc]

theorem Emits.unique (one : Emits n start stop us) (two : Emits n start stop vs) : us = vs :=
  List.append_cancel_left (one.symm.trans two)

def issued (n : Nat) (start stop : State α T) :=
  (session n (written stop)).drop (session n (written start)).length

theorem Emits.read (one : Emits n start stop us) : issued n start stop = us := by
  unfold issued
  rw [one,List.drop_left]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
