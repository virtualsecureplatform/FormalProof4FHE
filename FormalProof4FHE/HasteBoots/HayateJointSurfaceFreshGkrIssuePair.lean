module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueBind

@[expose] public section
/-! Follow the nested Result, its ControlFlow, and both tuple fields into the geometry check. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 135000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

def bindFlow (n : Nat) := okValue 1116 (geometryPair n)

structure IssuedPair (ver : Entry) (job : IssueArgs) (idx : Nat) (m : Heap) : Prop
    extends Issuing ver job idx m where
  depth : m (.localSlot 22) = .bits job.depth
  width : m (.localSlot 23) = .bits 8

def pairKeep := 22::23::issueRow

theorem IssuedPair.kept (st : IssuedPair ver job idx mem)
    (held : SavedSlots pairKeep mem after) : IssuedPair ver job idx after :=
  ⟨st.toIssuing.kept (held.thin (by decide)),
    (held.slot_eq (by decide)).trans st.depth,(held.slot_eq (by decide)).trans st.width⟩

theorem issue_branch (trn : Transition lib (issueFor ver) 18 mem after)
    (ret : mem (.localSlot 26) = bindResult n) :
    SavedSlots issueRow mem after ∧ after (.localSlot 25) = bindFlow n := by
  apply fixed_step (test := fun m => SavedSlots issueRow mem m ∧
    m (.localSlot 25) = bindFlow n) trn
  intro _ _ _
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem issue_discriminant (trn : Transition lib (issueFor ver) 19 mem after)
    (ret : mem (.localSlot 25) = bindFlow n) :
    SavedSlots issueRow mem after ∧ after (.localSlot 25) = bindFlow n := by
  apply fixed_step (test := fun m => SavedSlots issueRow mem m ∧
    m (.localSlot 25) = bindFlow n) trn
  intro _ _ _
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem Issuing.unpacked (st : Issuing ver job idx mem)
    (trn : Transition lib (issueFor ver) 20 mem after)
    (ret : mem (.localSlot 25) = bindFlow job.depth) :
    IssuedPair ver job idx after := by
  have result : SavedSlots issueRow mem after ∧
      after (.localSlot 22) = .bits job.depth ∧ after (.localSlot 23) = .bits 8 := by
    apply fixed_step (test := fun m => SavedSlots issueRow mem m ∧
      m (.localSlot 22) = .bits job.depth ∧ m (.localSlot 23) = .bits 8) trn
    intro _ _ _
    rw [←overwrite ret]
    cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
  exact ⟨st.kept result.1,result.2.1,result.2.2⟩

theorem IssuePrepared.issued (st : IssuePrepared ver job idx mem)
    (calls : IssueCalls lib ver) (ok : job.Valid)
    (run : AcceptsFrom lib (issueFor ver) post 15 mem) :
    ∃ t, IssuedPair ver job idx t ∧ AcceptsFrom lib (issueFor ver) post 23 t := by
  have rej := issue_errors ver calls.binder.clean
  obtain ⟨_,c,r⟩ := rej.edge (k := 18) run (by cases ver <;> decide +kernel)
  obtain ⟨_,a,w⟩ := rej.edge (k := 19) r (by cases ver <;> decide +kernel)
  obtain ⟨_,b,u⟩ := rej.edge (k := 20) w (by cases ver <;> decide +kernel)
  obtain ⟨_,d,t⟩ := rej.edge (k := 23) u (by cases ver <;> decide +kernel)
  obtain ⟨_,_,_,_,call⟩ := transition_inner (k := bindFor ver) (d := 26) c.transition
    (by cases ver <;> rfl)
  obtain ⟨live,ret⟩ := st.bound calls ok call (call.passed_body (issue_tag a.transition b))
  obtain ⟨s₁,v₁⟩ := issue_branch a.transition ret
  obtain ⟨s₂,v₂⟩ := issue_discriminant b.transition v₁
  exact ⟨_,(live.kept (s₁.trans s₂)).unpacked d.transition v₂,t⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
