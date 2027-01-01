module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionScope

@[expose] public section
/-! Interpret certified private method summaries as equations on the actual session token list. -/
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
open Caller.Messages (mark marks marks_append parentTokens parent_append Gap)
open Caller.Accounting (spent spent_append)
open HayateParentBytes (secondary)
open HayateRustUllbcCall (Request)
open Logged (Script Op)
open Cells (Choice Services)
variable {tags : List Bytes} {u v₀ : Base T} {mode : Logged.Method α T}
    {req : Request} {svc : Services α T} {tagged : Erasure.Note α}
    {radix : Loop.Wiring.Prelude.Radix} {other : Loop.Wiring.Prelude.Other}
    {ver : Version} {label payload : Bytes} {term : Token}
    {code : Script (Reply × T)}
variable {rule : ActionRule} {choice : Choice α T i j mem req}
    {D : Type} {init last : HayateFlow.Cursor} {result : D}
open Erasure (after instrument project)
variable {D₀ : Type} {data : D₀} {flag : Bool}
    {span : HayateRustRun.Span α (State α T)} {mark₀ : D₀}
variable {g : Visitor} {plan : HayateRustFlow.Plan} {stage : Stage}
    {f : Focus} {inner outer part : Window}
    {ps : List (Passage (State α T))}
open HayateRustFlow (Accepts)
variable {level : Extent} {key : String} {rest pre tail : List (Line α (State α T))}
    {cut : Cut α T} {test : Nat → Bool}

def Extent.Effect (level : Extent) (key : String) (ts : List Token) : Prop :=
  match level with
  | .silent => ts = []
  | .bindings => marks key ts = []
  | .digests => marks key (parentTokens ts) = []

theorem Extent.nil (level : Extent) (key : String) : level.Effect key [] := by
  cases level <;> rfl

theorem Extent.Effect.join (first : level.Effect key us) (last : level.Effect key vs) :
    level.Effect key (us ++ vs) := by
  cases level <;> simp only [Effect] at *
  · rw [first,last]; rfl
  · rw [marks_append,first,last]; rfl
  rw [parent_append,marks_append,first,last]; rfl

theorem Extent.collect
    (all : ∀ q ∈ es, level.Effect key (issued n q.data.start q.data.stop)) :
    level.Effect key (segmentTokens n es) := by
  induction es with
  | nil => exact level.nil _
  | cons q es ih =>
    exact (all _ List.mem_cons_self).join
      (ih fun _ mem => all _ (List.mem_cons_of_mem _ mem))

theorem ordinary_secondary (fresh : ordinaryBinding label = true)
    (ver : Version) (k : Nat) (payload : Bytes) :
    marks (secondary ver k) [.append label payload] = [] := by
  obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp fresh
  have clean : mark (secondary ver k) (.append label payload) = none := by
    unfold secondary
    split
    · exact Option.isNone_iff_eq_none.mp one
    exact Option.isNone_iff_eq_none.mp many
  simp [marks,clean]

theorem Extent.allowed (ok : level.foreign rule = true) (accepted : rule.Accepts us)
    (ver : Version) (k : Nat) : level.Effect (secondary ver k) us := by
  cases rule with
  | idle => rw [idle_nil accepted]; exact level.nil _
  | binding label =>
    rcases binding_tokens accepted with rfl | ⟨d,rfl⟩
    · exact level.nil _
    cases level with
    | silent => contradiction
    | bindings => exact ordinary_secondary ok ver k d
    | digests => exact ordinary_secondary ok ver k d
  | digest =>
    rcases digest_tokens accepted with rfl | ⟨a,d,rfl⟩
    · exact level.nil _
    cases level <;> first | contradiction | rfl
  | general => cases level <;> contradiction

theorem ActionTree.effect (tree : ActionTree α T n i l us) (safe : level.siteOK i l = true)
    (ver : Version) (k : Nat) : level.Effect (secondary ver k) us := by
  induction tree with
  | external dest ok =>
    rw [Extent.siteOK,dest] at safe
    exact Extent.allowed safe ok ver k
  | @nested i l j es dest path _ ih =>
    rw [Extent.siteOK,dest] at safe
    have ok := List.all_eq_true.mp level.valid j (List.contains_iff_mem.mp safe)
    have hits := plan_letters ((library j).certified path) ok
    exact Extent.collect fun e h => ih e h (hits e h)

theorem ActionEvents.effect (events : ActionEvents n i es)
    (safe : ∀ q ∈ es, level.siteOK i q.letter = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) (segmentTokens n es) :=
  Extent.collect fun e h => (events e h).effect (safe e h) ver k

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
