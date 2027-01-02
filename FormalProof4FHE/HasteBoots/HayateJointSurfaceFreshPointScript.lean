module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountInstall

@[expose] public section
/-! Read the complete prime-field challenge returned by a logged transcript call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
theorem returned_step {op : Op} {next : Logged.Reply → Script D}
    (run : Script.Returns w initial (.step op next) v stop₀ ts logs) :
    ∃ t mid xs us ys, op = Logged.request t ∧ HayateRustTokens.Event w initial t mid xs ∧
      ts = t :: us ∧ Script.Returns w mid (next (Logged.received w t mid xs)) v stop₀ us ys := by
  generalize eq : Script.step op next = code at run
  cases run with
  | done => contradiction
  | step ev _ _ _ rest =>
    cases eq
    exact ⟨_,_,_,_,_,rfl,ev,rfl,rest⟩

def primeScript (label : Bytes) (width : Nat) (respond : List Nat → D) : Script D :=
  .step (Logged.request (Feedback.note (typed true))) fun _ =>
  .step (Logged.request (Feedback.note (HayateTypedInput.marker false))) fun _ =>
  .step (.field label width) fun r =>
  .done (respond (match r.token with | .field _ _ ns => ns | _ => []))

theorem prime_returns (run : (primeScript label width respond).Returns w initial v stop₀ ts logs) :
    ∃ ns : List Nat, v = respond ns ∧ ts = Feedback.prime label width ns ∧
      ns.length = width ∧ width ≤ 548 := by
  obtain ⟨t,_,_,_,_,same,ev,rfl,tail₁⟩ := returned_step run
  have et : t = Feedback.note (typed true) :=
    FixedToken.unique (.message _ _) same.symm ev
  subst t
  obtain ⟨u,_,_,_,_,same,ev,rfl,tail₂⟩ := returned_step tail₁
  have eu : u = Feedback.note (HayateTypedInput.marker false) :=
    FixedToken.unique (.message _ _) same.symm ev
  subst u
  obtain ⟨t,_,_,_,_,same,ev,rfl,rest⟩ := returned_step tail₂
  cases ev <;> simp only [Logged.request, Op.field.injEq] at same <;> try contradiction
  rename_i a m z _ bounded _ read
  obtain ⟨rfl,rfl⟩ := same
  cases rest
  refine ⟨z.values,rfl,rfl,?_,bounded⟩
  obtain ⟨k,rfl,done⟩ := (HayateStreamField.result _ _ _).mp read
  exact NativeFieldVector.completed_length _ k _ _ _ done

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
