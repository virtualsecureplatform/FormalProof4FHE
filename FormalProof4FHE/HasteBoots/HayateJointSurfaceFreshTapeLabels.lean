module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeRole

@[expose] public section
/-! Certify the mandatory transcript calls and their order for each Rust verifier. -/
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
/-- Keep only mandatory, single-target stages. Loop calls and alternatives
may occur in between these stages. -/
def containsCalls : HayateRustFlow.Plan → List Nat → Bool
  | _,[] => true
  | [],_::_ => false
  | s::ss,l::ls => containsCalls ss (if s.must == [l] then ls else l::ls)

def LabelsIn (ids : List Nat) (ts : List (Line α (State α T))) :=
  List.Sublist ids (ts.map (·.letter))

theorem calls_present (order : Follows plan ts) (check : containsCalls plan ids = true) :
    LabelsIn ids ts := by
  unfold LabelsIn
  induction order generalizing ids with
  | nil =>
    cases ids
    · exact .slnil
    contradiction
  | @repeatCall p ps j t x here tail ih =>
    exact .cons _ (ih check)
  | @advance p ps j t x here tail ih =>
    cases ids with
    | nil => exact List.nil_sublist _
    | cons l ls =>
      rw [containsCalls] at check
      split at check
      · rename_i hit
        rw [beq_iff_eq.mp hit,List.mem_singleton] at here
        subst j
        exact .cons_cons _ (ih check)
      exact .cons _ (ih check)

/-- Optional sites have letter zero. The remaining letters designate the
header, known input challenges, fold weights, product, lookup, accumulator
and last verification call, in execution order. -/
structure RoleSites where
  header : Nat
  known : Nat
  weights : Nat
  product : Nat
  lookup : Nat
  accumulator : Nat
  last : Nat

def roleSites (b : Bool) (v : HayateRustEntry.Entry) : RoleSites :=
  match b,v with
  | true,.direct16 => ⟨11,0,0,13,14,15,16⟩
  | true,.batch => ⟨5,0,7,9,11,0,12⟩
  | true,.general17 => ⟨6,0,8,10,12,0,13⟩
  | false,.direct16 => ⟨2,6,0,9,10,0,11⟩
  | false,_ => ⟨5,6,8,10,12,0,14⟩

def RoleSites.labels (r : RoleSites) :=
  [r.header,r.known,r.weights,r.product,r.lookup,r.accumulator,r.last].filter (· != 0)

theorem role_calls (order : Follows (library (HayateRustVerifiers.role b v)).plan ts) :
    LabelsIn (roleSites b v).labels ts := by
  apply calls_present order
  cases b <;> cases v <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
