module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsEntry

@[expose] public section
/-! Project a passed top-products request to a successful repeated-products frame. -/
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
set_option maxRecDepth 62000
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
theorem TopState.invoke
    (st : TopState ta idx seen mem)
    (src : ta.rows[idx]? = some (requestData (configData logical rows reps) slots))
    (fixed : value push (configData logical rows reps) = configData logical rows reps)
    (preserve : ∀ ms, ta.mults[idx]? = some (.vector ms) → value push (.vector ms) = .vector ms)
    (stable : value push (.vector ta.top) = .vector ta.top)
    (tickets : value push (.vector seen) = .vector seen)
    (calls : TopMethods machine) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 68 post stop (some 10) mem start) (ok : passed 68 post) :
    ∃ mid ms fuel depth heap xs inner ans y m,
      SameSession start mid [.append requestLabel (HayatePayload.ordinal idx)] ∧
      ta.mults[idx]? = some (.vector ms) ∧ Frame machine fuel depth 82 mid heap xs inner ans y ∧
      passed 82 inner ∧ RepeatInput (requestArgs ta idx logical reps rows ms) (enter 82 heap xs) ∧
      enter 82 heap xs (.localSlot 6) = .vector seen ∧ TopIndex ta idx m ∧
      m (.localSlot 22) = ans.value ∧ Resumes machine 68 post stop (some 17) m y := by
  obtain ⟨_,_,s₁,a,t₁⟩ := st.emit calls ran
  obtain ⟨_,b,tx,num,pos,t₂⟩ := a.position t₁
  obtain ⟨_,k₁,cfg,n,t₃⟩ := b.config pos t₂
  obtain ⟨_,_,ms,s₂,k₂,read,view,t₄⟩ := (b.kept (k₁.thin (by decide))).count_view n calls t₃
  have keep := k₁.trans (k₂.thin (by decide))
  have before := b.kept (keep.thin (by decide))
  have wire := before.repeat_wire ((keep.slot_eq (by decide)).trans tx)
    ((keep.slot_eq (by decide)).trans num) ((k₂.slot_eq (by decide)).trans cfg) view
  obtain ⟨_,_,ev,_,call,rest⟩ := t₄.child_call (k := 82) (d := 22) (pc := some 17)
    (by decide +kernel) (fun _ => rfl)
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,frame⟩ := call.frame
  have current := before.toTopIndex.toTopInput.kept (live.thin (by decide))
  obtain ⟨input,out⟩ :=
    current.repeat_entry src read fixed (preserve ms read) stable tickets sent frame.size
  have held := call.writer (id := ta.id) rfl (by rw [sent];rfl) live (by decide)
  exact ⟨_,_,_,_,_,_,_,_,_,_,s₁.silent s₂,read,frame,call.passed_body (repeat_success clean rest ok),
    input,out,before.toTopIndex.across held,call.stored,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
