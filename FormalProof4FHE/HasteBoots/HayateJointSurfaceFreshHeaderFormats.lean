module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderOrigin

@[expose] public section
/-! Associate the five concrete append sites with the exact Rust label and message layout. -/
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
variable {ops : List Token} {test : List Token → Prop}
    {label₁ : Bytes} {payload : Option Bytes} {name₀ : String} {schedule : InitialSchedule}

inductive HeaderSite where
  | direct
  | fused
  | prefixed
  | single
  | batched

def headerSite : Bool → Entry → HeaderSite
  | true,.direct16 => .direct
  | true,.batch => .fused
  | true,.general17 => .prefixed
  | false,.direct16 => .single
  | false,_ => .batched

def HeaderSite.site : HeaderSite → Nat × Nat
  | .direct => (5,99)
  | .fused => (6,104)
  | .prefixed => (7,149)
  | .single => (58,34)
  | .batched => (20,107)

def HeaderSite.heading : HeaderSite → String
  | .direct => HayateParentBytes.name .fused 1
  | .fused => HayateParentBytes.name .fused 2
  | .prefixed => HayateParentBytes.name .prefixed 1
  | .single => HayateParentBytes.secondary .fused 1
  | .batched => HayateParentBytes.secondary .fused 2

theorem header_site (b : Bool) (v : Entry) :
    (headerSite b v).site = (headerMethod b v,headerPC b v) := by
  cases b <;> cases v <;> rfl

theorem header_label (h : HeaderSite) :
    serviceRule h.site.1 h.site.2 = .binding (utf8 h.heading) := by
  cases h <;> rfl

abbrev HeaderWriter := HeaderSite → Heap → List Datum → Option Bytes

def HeaderMethods (machine : Imports (State α T)) (writer : HeaderWriter) :=
  ∀ h : HeaderSite, EmitsAt machine h.site.1 h.site.2
    (fun m q => CountsAs (utf8 h.heading) (writer h m q.values))

def protectHeader (c : Choice α T i j mem req) :=
  if scopedFrame i then checkChoice c else c

theorem protected_script {code : Cells.Program T i j mem req}
    (fixed : FixedScript ops code) : FixedScript ops (checkProgram code) := by
  induction code generalizing ops with
  | done r => cases r; cases ops <;> first | contradiction | exact trivial
  | step op next ih =>
    cases ops with
    | nil => contradiction
    | cons t ts => exact ⟨fixed.1,fixed.2.1,fun v => ih v (fixed.2.2 v)⟩

theorem protected_write {ordinary : Cells.deferred i j = false}
    {hit : reference (siteHooks i j) ≠ none} {post : serviceRule i j = .binding label₁}
    (respond : LinkReply T i j mem req) (x : Base T) :
    Writes (CountsAs label₁ payload)
      ((protectHeader (α := α) (writeAction ordinary hit post payload respond).asChoice).method x) := by
  rw [protectHeader]
  split
  case isFalse => exact write_action x
  cases payload with
  | none => exact trivial
  | some d =>
    refine ⟨[.append label₁ d],⟨d,rfl,rfl⟩,?_⟩
    have fixed {rule : ActionRule} (h : rule = .binding label₁) :
        FixedScript [.append label₁ d]
          ((h.symm ▸ ActionBody.write d (fun r => respond [r]) :
            ActionBody (Output i j mem req × T) rule).program) := by
      subst rule
      exact ⟨.message ..,rfl,fun _ => trivial⟩
    exact fixed_erase (protected_script (fixed post))


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
