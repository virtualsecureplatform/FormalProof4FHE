module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackReady

@[expose] public section
/-! Locate the stacked parent with the submitted proof, checked geometry and the actual returned point. -/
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
set_option maxHeartbeats 8600000
set_option maxRecDepth 86000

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

variable {tx ℓ : Nat} {g : AlgebraArgs} {rows : List Datum}

open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest}

open Parents (Before)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (okValue)
variable {pt triples : List Datum} {query : Datum} {gateRows sources : List Datum}
def StackParent (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (k : Nat) (packet : Datum) (pt : List Datum) :=
  ∃ fuel depth x m ys post ans y call ps ℓ tail,
    VisitedFrame machine point input fuel depth (stackFrame b) x m ys post ans y call ps ∧
    StackReady b k input.api packet ℓ tail ∧
    tail (.localSlot (stackReg b 176)) = okValue 367 (.vector pt) ∧
    AcceptsFrom machine (stackFrame b) post (stackPC b 126) tail

theorem ActionSource.stack_parent (source : ActionSource table obj setup w device)
    (init : Started input) (small : k ≤ 1024)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (stamps : StampOrigin (monitored table obj setup w device) input ids)
    (geom : ProfileWords input.heap (.root (.allocation 0)) (lookupWords b input.api.kind))
    (nums : RotationNumbers (monitored table obj setup w device) (decode table point) input k)
    (extra : SharedRows (monitored table obj setup w device))
    (jobs : JobMethods (monitored table obj setup w device) make (jobSite b input.api.kind))
    (calls : SplitCalls (monitored table obj setup w device) b)
    (service : CountServices (monitored table obj setup w device) radix)
    (plan : BasisPlan radix other) (stacked : input.api.kind ≠ .direct16)
    (call : WrapperReturn (monitored table obj setup w device) (decode table point) input b origin
      (okValue 367 (.vector pt))) :
    StackParent (monitored table obj setup w device) (decode table point) input b k packet pt := by
  obtain ⟨_,_,_,baseMem,argv,_,_,_,_,_,_,_,visit,_,seen,event,ret,_⟩ := call
  have entered : AtEntry (monitored table obj setup w device) (decode table point) input
      (lookupWrapper b input.api.kind) _ := ⟨_,_,_,_,_,_,visit.1,rfl⟩
  have params := source.wrapper_param info stamps geom entered
  have row := source.row_wrapper init info entered
  have parent : lookupWrapper b input.api.kind = stackFrame b := by
    cases h : input.api.kind <;> cases b <;> first | rfl | contradiction
  rw [parent] at entered visit row seen params
  rw [show rowEnd (stackFrame b) = stackPC b 122 by cases b <;> rfl] at seen
  have counts := entered.stack_gates info.entry info.prelude info.digits nums
  have ready : StackInputs b k (enter (stackFrame b) baseMem argv) := by
    have base₀ := params.batch_base stacked small counts
    rw [show baseDepth b input.api.kind = baseDepth b .batch by
      cases h : input.api.kind <;> cases b <;> first | rfl | contradiction] at base₀
    refine ⟨base₀,?_⟩
    rintro rfl
    exact entered.stack_ring info.entry nums
  have basis := entered.basis info.entry info.prelude plan service.basis
  have issued : JobMethods (monitored table obj setup w device) make (jobSite b .batch) := by
    cases h : input.api.kind <;> first | contradiction | rw [h] at jobs; exact jobs
  have run := visit.2.2.2
  obtain ⟨_,edge⟩ := receipt_inner (k := 22) (d := stackReg b 176) (seen.valid run)
    seen.pc event (by cases b <;> decide +kernel)
  obtain ⟨_,prepared⟩ := ready.returned info.storage extra calls service info.prelude plan
    basis issued row (seen.prefix_run run) edge
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,prepared,edge.stored.trans ret,
    seen.resume_at run visit.2.2.1 (by cases b <;> decide) (by cases b <;> decide +kernel)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
