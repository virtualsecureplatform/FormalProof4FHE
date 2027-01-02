module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatPush

@[expose] public section
/-! Extract the indexed comparison and exact ticket update from a successful repetition. -/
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
def RepeatCheck (rep : RepeatOperations) (layer : LayerOperations) (cub : CubicOperations)
    (table mults top : List Datum) (u : Sextic) (n : Nat) : Prop :=
  ∃ lhs rhs x y, top[n]? = some (pairCell lhs rhs) ∧
    layer.multiply (sexticCell lhs) (sexticCell rhs) = some x ∧
    rep.product table (sexticCell u) mults = some y ∧
    cub.different (sexticCell x) (sexticCell y) = some false

theorem RepeatState.advance
    (st : RepeatState ra idx seen mem)
    (draw₀ : mem (.localSlot 15) = repeatDraw pw table u₀)
    (pairs₀ : ∀ i, i < ra.top.length → ∃ a b, ra.top[i]? = some (pairCell a b))
    (bound : idx + 1 < 2^64)
    (calls : RepeatMethods machine rep layer cub) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 82 post stop (some 10) mem start) (ok : passed 82 post) :
    ∃ mid m, SameSession start mid [] ∧
      RepeatState ra (idx+1) (seen ++ [ticketCell ra.request pw u₀]) m ∧
      RepeatCheck rep layer cub table ra.mults ra.top u₀ seen.length ∧
      Resumes machine 82 post stop (some 1) m mid := by
  obtain ⟨_,_,s₁,a,w,t,u,pos,t₁⟩ := st.ticket_count draw₀ calls ran
  obtain ⟨_,_,row⟩ := pairs₀ _ (a.in_range pos t₁)
  obtain ⟨_,_,_,s₂,k₂,mul,left,t₂⟩ := a.multiply pos row calls t₁
  obtain ⟨_,_,s₃,k₃,ref,view,t₃⟩ :=
    repeat_table ((k₂.slot_eq (by decide)).trans t) calls t₂
  have kept := k₂.trans (k₃.thin (by decide))
  obtain ⟨_,_,_,s₄,k₄,prod,right,t₄⟩ := (a.kept (kept.thin (by decide))).product
    ((kept.slot_eq (by decide)).trans t) ((kept.slot_eq (by decide)).trans u) view calls t₃
  obtain ⟨_,_,s₅,k₅,diff,t₅⟩ :=
    repeat_compare ((k₄.slot_eq (by decide)).trans ref)
      ((k₄.slot_eq (by decide)).trans ((k₃.slot_eq (by decide)).trans left)) right calls clean t₄ ok
  have live := (kept.trans (k₄.thin (by decide))).trans k₅
  obtain ⟨_,_,s₆,updated,rest⟩ := (a.kept (live.thin (by decide))).push_ticket
    ((live.slot_eq (by decide)).trans w) ((live.slot_eq (by decide)).trans u) bound calls clean t₅
  exact ⟨_,_,((((s₁.silent s₂).silent s₃).silent s₄).silent s₅).silent s₆,
    updated,⟨_,_,_,_,row,mul,prod,diff⟩,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
