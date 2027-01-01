module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderDirect

@[expose] public section
/-! Locate the header entry in all four programs and recover its actual foreign call. -/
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

set_option maxHeartbeats 20000000 in
theorem ActionSource.header_call (source : ActionSource table obj setup w device)
    (init : Started input)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth (role b v) start mem xs post ans stop a path)
    (seen : e ∈ frameEvents (decode table point) (role b v) a path)
    (site : e.letter = (roleSites b v).header) :
    CurrentCall (monitored table obj setup w device) (decode table point)
      input (headerMethod b v) (headerPC b v) (sessionIndex b)
      (issued (sessionIndex b) e.data.start e.data.stop) := by
  have now := source.role_time init visit seen (by rw [site]; cases b <;> cases v <;> decide)
  cases b <;> cases v
  · exact (current_child (j := 30) (k := 58) source.boundary visit seen
      (by rw [site]; decide +kernel) (by rw [site]; rfl) now).direct_header source
  all_goals
    refine current_foreign (name := "helper::transcript::impl::append_message")
      visit seen ?_ (by decide) ?_ now
    · rw [site]
      decide +kernel
    rw [site]
    rfl

def OpeningHeader (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (ts : List Token) :=
  ∃ pre us, Warm 2 pre ∧ HeaderCall machine point input b us ∧ ts = pre ++ us

theorem RecordedRole.header (source : ActionSource table obj setup w device)
    (init : Started input) (installed : Constructors (monitored table obj setup w device))
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input b parts)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input) :
    OpeningHeader (monitored table obj setup w device) (decode table point) input b parts.header := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,valid,rfl⟩ := run
  have prefix₀ := source.warm_role init installed visit
  have silent := ((source.parent visit lifted).sections_clean
    (parent_sections b input.api.kind) .fused 1).header
  obtain ⟨q,seen,letter,tokens⟩ := valid.1.event (section_members _ _).1
    (by cases b <;> cases input.api.kind <;> decide) (sessionIndex b)
  refine ⟨_,_,prefix₀,source.header_call init visit seen letter,?_⟩
  simp only [Sections.tokens,silent,tokens,List.nil_append]


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
