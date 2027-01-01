module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderSites

@[expose] public section
/-! Each recorded lookup retains the preamble and the actual Rust header invocation. -/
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

theorem ReaderRole.header (source : ActionSource table obj setup w device)
    (init : Started input) (installed : Constructors (monitored table obj setup w device))
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input b parts)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input) :
    OpeningHeader (monitored table obj setup w device) (decode table point) input b parts.header := by
  cases run with
  | singleRotation _ raw _ _ | singleKey _ raw _ _ | fused _ raw | prefixed _ raw _ | batchKey _ raw =>
    have found := raw.header source init installed lifted
    exact found

theorem LookupRole.header (source : ActionSource table obj setup w device)
    (init : Started input) (installed : Constructors (monitored table obj setup w device))
    (run : LookupRole (monitored table obj setup w device) (decode table point) input b parts words)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input) :
    OpeningHeader (monitored table obj setup w device) (decode table point) input b parts.header := by
  obtain ⟨_,_,_,raw,_,_,_,rfl⟩ := run
  have found := raw.header source init installed lifted
  exact found

def headerTitle (b : Bool) (v : Version) (k : Nat) :=
  if b then HayateParentBytes.name v k else HayateParentBytes.secondary v k

def PublishedAt (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (title : String) (data : Bytes) :=
  ∀ us, HeaderCall machine point input b us → us = [.append (utf8 title) data]

theorem OpeningHeader.published (located : OpeningHeader machine point input b us)
    (posted : PublishedAt machine point input b (headerTitle b ver k) text₀) :
    HeaderBlock (headerTitle b ver k) (HayateParentBytes.secondary ver k) text₀ us := by
  obtain ⟨pre,words,warm,hit,rfl⟩ := located
  rw [posted _ hit]
  refine ⟨pre,rfl,?_,(warm.gaps ver k).2⟩
  cases b
  · exact (warm.gaps ver k).2
  exact (warm.gaps ver k).1


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
