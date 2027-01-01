module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmPlan

@[expose] public section
/-! Preamble tokens may contain independent hashes and setup bindings but no reader marks. -/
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

def Warm (limit : Nat) (ts : List Token) :=
  (∀ v k, marks (HayateParentBytes.name v k) (parentTokens ts) = [] ∧
    marks (HayateParentBytes.secondary v k) (parentTokens ts) = []) ∧ spent ts ≤ limit

theorem Warm.empty (limit : Nat) : Warm limit [] :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,Nat.zero_le _⟩

theorem Warm.add (first : Warm n us) (last : Warm m vs) : Warm (n+m) (us ++ vs) := by
  refine ⟨fun v k => ?_,by rw [spent_append]; exact Nat.add_le_add first.2 last.2⟩
  simp only [parent_append,marks_append,(first.1 v k).1,(first.1 v k).2,(last.1 v k).1,
    (last.1 v k).2,List.append_nil,and_self]

theorem Warm.relax (ok : Warm n us) (le : n ≤ m) : Warm m us :=
  ⟨ok.1,ok.2.trans le⟩

theorem Warm.digest (good : ActionRule.digest.Accepts us) : Warm 1 us := by
  rcases digest_tokens good with rfl | ⟨addr,d,rfl⟩
  · exact empty _
  exact ⟨fun _ _ => ⟨rfl,rfl⟩,Nat.le_refl 1⟩

def warmLabel (label : Bytes) :=
  [utf8 "classical trusted profile",utf8 "HasteBoots merkle hash suite v1"].contains label

theorem Warm.binding (tagOk : warmLabel label₀ = true)
    (good : (ActionRule.binding label₀).Accepts us) : Warm 0 us := by
  rcases binding_tokens good with rfl | ⟨d,rfl⟩
  · exact empty _
  refine ⟨fun v k => ?_,Nat.le_refl 0⟩
  simp only [warmLabel,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at tagOk
  rcases tagOk with rfl | rfl
  all_goals
    constructor
    · change marks (HayateParentBytes.name v k) [.append _ []] = []
      unfold HayateParentBytes.name
      split
      · decide +kernel
      split <;> decide +kernel
    change marks (HayateParentBytes.secondary v k) [.append _ []] = []
    unfold HayateParentBytes.secondary
    split <;> decide +kernel

theorem Warm.gaps (ok : Warm 2 us) (ver : Version) (k : Nat) :
    Gap (HayateParentBytes.name ver k) us ∧ Gap (HayateParentBytes.secondary ver k) us :=
  ⟨⟨(ok.1 ver k).1,ok.2.trans (by decide)⟩,⟨(ok.1 ver k).2,ok.2.trans (by decide)⟩⟩

theorem Warm.with_header (ok : Warm 2 us) (ver : Version) (k : Nat) (payload : Bytes) :
    HeaderBlock (HayateParentBytes.name ver k) (HayateParentBytes.secondary ver k) payload
      (us ++ [.append (utf8 (HayateParentBytes.name ver k)) payload]) :=
  ⟨us,rfl,ok.gaps ver k⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
