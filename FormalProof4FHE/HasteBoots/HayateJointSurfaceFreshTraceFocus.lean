module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateRecorded

@[expose] public section
/-! Certify the nested point and zero-reader sites against the strong accepted Rust call orders. -/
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
inductive Focus
  | hadamard
  | relation
  | monomial
  | prefixProduct
  | rotation
  | extract
  | known
  | knownInput
  | cyclic
  | bind
  | accPoint

def Focus.parent : Focus → Nat
  | .hadamard => 8
  | .relation => 9
  | .monomial => 11
  | .prefixProduct => 12
  | .rotation => 50
  | .extract => 79
  | .known => 78
  | .knownInput => 59
  | .cyclic => 50
  | .bind => 10
  | .accPoint => 48

def Focus.letter : Focus → Nat
  | .hadamard => 1
  | .relation => 1
  | .monomial => 3
  | .prefixProduct => 4
  | .rotation => 2
  | .extract => 1
  | .known => 1
  | .knownInput => 3
  | .cyclic => 1
  | .bind => 2
  | .accPoint => 4

def Focus.block : Focus → Nat
  | .hadamard => 0
  | .relation => 64
  | .monomial => 80
  | .prefixProduct => 151
  | .rotation => 64
  | .extract => 2
  | .known => 2
  | .knownInput => 23
  | .cyclic => 33
  | .bind => 7
  | .accPoint => 104

def Focus.child : Focus → Nat
  | .hadamard => 9
  | .relation => 25
  | .monomial => 25
  | .prefixProduct => 25
  | .rotation => 11
  | .extract => 25
  | .known => 59
  | .knownInput => 51
  | .cyclic => 10
  | .bind => 48
  | .accPoint => 51

def Focus.orderPlan : Focus → HayateRustFlow.Plan
  | .hadamard => Caller.hadamard.plan
  | .relation => Caller.relation.transcript
  | .monomial => Caller.monomial.transcript
  | .prefixProduct => Caller.prefixMono.transcript
  | .rotation => Caller.rotationStep.transcript
  | .extract => Caller.extractStep.transcript
  | .known => Caller.knownStep.transcript
  | .knownInput => Caller.knownPoint.transcript
  | .cyclic => Caller.rotationStep.transcript
  | .bind => Caller.accumulator.plan
  | .accPoint => Caller.accBind.transcript

theorem Focus.order {D : Type} {t : List (Event D)} (r : Focus)
    (ok : HayateRustFlow.Accepts (library r.parent).code t) :
    Follows r.orderPlan t := by
  cases r with
  | hadamard => exact Caller.hadamard.sequence ok
  | relation => exact Caller.relation.order ok
  | monomial => exact Caller.monomial.order ok
  | prefixProduct => exact Caller.prefixMono.order ok
  | rotation => exact Caller.rotationStep.order ok
  | extract => exact Caller.extractStep.order ok
  | known => exact Caller.knownStep.order ok
  | knownInput => exact Caller.knownPoint.order ok
  | cyclic => exact Caller.rotationStep.order ok
  | bind => exact Caller.accumulator.sequence ok
  | accPoint => exact Caller.accBind.order ok

set_option maxHeartbeats 28000000 in
theorem Focus.certified (r : Focus) :
    Located r.parent r.letter r.block ∧
    ((library r.parent).sites r.letter).target = .body r.child ∧
    containsCalls r.orderPlan [r.letter] = true ∧ r.letter ≠ 0 := by
  cases r <;> exact ⟨by decide +kernel,rfl,by decide +kernel,by decide⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
