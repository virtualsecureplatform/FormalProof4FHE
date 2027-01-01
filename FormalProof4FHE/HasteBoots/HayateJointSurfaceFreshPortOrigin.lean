module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootReceipts

@[expose] public section
/-! Give each indexed opening in the final log a physical call site, request and heap in a reachable Rust frame. -/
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
open Erasure (Base State watch project)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {point : Decode α (State α T)} {machine : Imports (State α T)}
    {input : Input α (State α T)} {step₀ : Passage (State α T)}
    {path : List (Passage (State α T))} {ev : Receipt} {reg : ArgumentsAt α}
    {svc : Cells.Services α T} {radix : Radix} {other : Other}
    {name : String} {P : Nat → ArgumentsAt α → Prop}

def portsOf (x : State α T) := (watch x).openings.map Prod.fst

def PortOrigin (lib : Imports (State α T)) (pick : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (reg : ArgumentsAt α) :=
  ∃ i fuel depth x mem xs post ans y a ps p ev,
    VisitedFrame lib pick input fuel depth i x mem xs post ans y a ps ∧ p ∈ ps ∧
    port i p.number = true ∧ p.event = some ev ∧
    lib.foreign i p.number p.start ev.taken ev.request = some (ev.answer,p.stop) ∧
    (portsOf p.start).length = n ∧ reg = argumentsAt (pick i a p) p.start.1

/-- Only newly appended positions require a witness. This condition
composes even when private calls nest and old entries are repeated. -/
def Origins (P : Nat → ArgumentsAt α → Prop) (x y : State α T) :=
  ∀ j reg, (portsOf y)[j]? = some reg → (portsOf x)[j]? = some reg ∨ P j reg

theorem origins_refl (x : State α T) : Origins P x x := fun _ _ h => .inl h

theorem Origins.then_origin (left : Origins P start mid) (right : Origins P mid stop) :
    Origins P start stop := by
  intro i reg got
  exact (right i reg got).elim (left i reg) Or.inr

theorem new_origin (step : watch stop = (watch start).enter reg)
    (origin : P (portsOf start).length reg) : Origins P start stop := by
  have ports : portsOf stop = portsOf start ++ [reg] := by
    simp only [portsOf,step,CallLog.enter,List.map_append,List.map_cons,List.map_nil]
  intro j r hit
  rw [ports] at hit
  by_cases h : j < (portsOf start).length
  · left
    rwa [List.getElem?_append_left h] at hit
  right
  have len := (List.getElem?_eq_some_iff.mp hit).choose
  rw [List.length_append,List.length_singleton] at len
  have here : j = (portsOf start).length := by omega
  subst j
  rw [List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero] at hit
  exact Option.some.inj hit ▸ origin

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
