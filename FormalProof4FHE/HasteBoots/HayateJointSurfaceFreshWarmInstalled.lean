module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmParent

@[expose] public section
/-! Connect the five constructor blocks to the checked transcript initialization schedule. -/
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
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open WhirProofBytes (Index Vec)
open WhirMultiProof (Raw)
open HayateRustRun (Span)
open HayateRustUllbcCall (Request)
open HayateRustAccepted (Surface)
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
open Parents (Nested)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustUllbcRelocate (push value)
variable {radix : Radix} {other : Other} {b : Bool} {v : Entry}
    {api : Surface} {ys : List Datum} {packet : Datum} {matrix : Vec (Vec Index)}
    {data : Bool → Vec (Vec Index)} {origin middle taken : Heap}
    {r s d len : Nat} {words : LookupTape}
open Caller.Accounting (spent spent_append)
open Caller.Messages (Gap HeaderBlock marks parentTokens marks_append parent_append)
variable {parts : RoleTokens} {ver : Version} {plan : HayateRustFlow.Plan} {label₀ : Bytes}
    {title : String} {tag : Erasure.Note α} {text₀ : Bytes}
    {e : Line α (State α T)} {f : Passage (State α T)} {z : Window}
open HayateRustFlow (Accepts)
variable {idx budget m : Nat} {level : Extent} {st : Erasure.Tape}
open Cells (Output Choice)
variable {ad : StatementAdapters} {r₀ : RosterMethods} {reader : PortReader α}
    {checker : PureFn} {svc : LinkServices α T} {x : Base T} {req : Request}

structure InitialSchedule where
  frames : List Token
  fixed : ∀ t ∈ frames, FixedToken t
  clean : ∀ l ∈ constructorLetters, Warm 0 (frames.take (constructorCount l))

variable {schedule : InitialSchedule}

def LinkServices.warmSelect (svc : LinkServices α T) (schedule : InitialSchedule) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 38,14,x,m,q => commandAction rfl (by decide) rfl
      (schedule.frames.take 5) (svc.respond 38 14 x m q)
  | 38,20,x,m,q => commandAction rfl (by decide) rfl
      (schedule.frames.take 4) (svc.respond 38 20 x m q)
  | 38,27,x,m,q => commandAction rfl (by decide) rfl
      (schedule.frames.take 3) (svc.respond 38 27 x m q)
  | 38,36,x,m,q => commandAction rfl (by decide) rfl
      (schedule.frames.take 2) (svc.respond 38 36 x m q)
  | 38,38,x,m,q => commandAction rfl (by decide) rfl
      (schedule.frames.take 1) (svc.respond 38 38 x m q)
  | i,j,x,m,q => svc.base.select i j x m q

def LinkServices.warmup (svc : LinkServices α T) (schedule : InitialSchedule) :
    LinkServices α T :=
  { svc with base := { svc.base with select := svc.warmSelect schedule } }

theorem warm_select (letter : l ∈ constructorLetters) :
    (linkTable radix other ad r₀ reader checker ((svc.warmup schedule).costed radix).rows).select
      38 (constructorPC l) x mem req =
      (svc.warmSelect schedule 38 (constructorPC l) x mem req).asChoice.method x := by
  rw [link_select (show baseSite ad r₀ checker 38 (constructorPC l) = true from rfl)]
  simp only [constructorLetters,List.mem_cons,List.not_mem_nil,or_false] at letter
  rcases letter with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem warm_writes (letter : l ∈ constructorLetters) :
    Writes (fun ts => ts = schedule.frames.take (constructorCount l))
      ((svc.warmSelect schedule 38 (constructorPC l) x mem req).asChoice.method x) := by
  have fixed : ∀ t ∈ schedule.frames.take (constructorCount l), FixedToken t :=
    fun t h => schedule.fixed t (List.mem_of_mem_take h)
  simp only [constructorLetters,List.mem_cons,List.not_mem_nil,or_false] at letter
  rcases letter with rfl | rfl | rfl | rfl | rfl <;>
    simp only [constructorPC,LinkServices.warmSelect] <;> exact command_action fixed x

theorem LinkServices.constructors
    (ok : (linkTable radix other ad r₀ reader checker ((svc.warmup schedule).costed radix).rows).Handles
      obj setup w device) :
    Constructors (monitored
      (linkTable radix other ad r₀ reader checker ((svc.warmup schedule).costed radix).rows)
      obj setup w device) := by
  intro l letter
  have emits : EmitsAt (monitored
      (linkTable radix other ad r₀ reader checker ((svc.warmup schedule).costed radix).rows)
      obj setup w device) 38 (constructorPC l)
      (fun _ _ ts => ts = schedule.frames.take (constructorCount l)) := by
    refine writes_at ok ?_
    intro x m q
    rw [warm_select letter]
    exact warm_writes letter
  intro x m q ans y run
  rw [emits _ _ _ _ _ run]
  exact schedule.clean _ letter


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
