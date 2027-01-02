module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobHistory

@[expose] public section
/-! Recover both concrete call frames from the reached algebra frame and the active lookup role. -/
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
variable {make : JobBuilder} {js : JobSite}

def JobRoute (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (after : Heap) :=
  let i := lookupWrapper b input.api.kind
  let j := innerVerifier input.api.kind
  ∃ m t, AtEntry machine point input i m ∧ Nested machine i (rowEnd i) j m t ∧
    Nested machine j (rowEnd j) (algebraFor input.api.kind) t after

theorem ActionSource.job_route (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (reached : Reach (monitored table obj setup w device) (decode table point)
      input (algebraFor input.api.kind) start mem xs ans stop a)
    (now : (written start).closed.length = sessionIndex b) :
    JobRoute (monitored table obj setup w device) (decode table point) input b
      (enter (algebraFor input.api.kind) mem xs) := by
  obtain ⟨i,j,_,_,_,_,_,_,inner,allowed,tick,second⟩ := source.row_link reached
    (by cases input.api <;> decide)
  obtain ⟨live,site⟩ := row_algebra_arc allowed (by cases input.api.kind <;> decide)
  obtain ⟨_,dest,_⟩ := (source.row_flow init info inner).inner live
  have middle := (tick (.inr (.inl live))).symm.trans now
  obtain ⟨rfl,_⟩ := site _ dest
  subst i
  obtain ⟨i,j,_,_,_,_,_,_,parent,allowed,tick,first⟩ := source.row_link inner
    (by cases input.api <;> decide)
  obtain ⟨live,site⟩ := row_inner_arc allowed live
  obtain ⟨role₀,dest,when₀,_⟩ := (source.row_flow init info parent).wrapper live
  obtain rfl := session_eq (when₀.symm.trans ((tick (.inl live)).symm.trans middle))
  obtain ⟨rfl,_⟩ := site _ _ dest
  subst i
  exact ⟨_,_,⟨_,_,_,_,_,_,parent,rfl⟩,first,second⟩

theorem JobMethods.forwarded
    (calls : JobMethods machine make (jobSite b v)) (ok : StableJobs make)
    (first : Nested machine (lookupWrapper b v) (rowEnd (lookupWrapper b v)) (innerVerifier v)
      origin middle) (second : Nested machine (innerVerifier v) (rowEnd (innerVerifier v))
      (algebraFor v) middle post) (storage : JobStorage machine) :
    JobInputs make b 4 post := by
  cases v <;> cases b
  · exact (calls.delivered ok first).direct ok second
  · exact (calls.delivered ok first).direct ok second
  all_goals exact (calls.delivered ok first).stacked ok storage second

theorem JobRoute.jobs (route : JobRoute machine point input b post)
    (calls : JobMethods machine make (jobSite b input.api.kind)) (ok : StableJobs make)
    (storage : JobStorage machine) : JobInputs make b 4 post := by
  obtain ⟨_,_,_,first,second⟩ := route
  exact calls.forwarded ok first second storage

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
