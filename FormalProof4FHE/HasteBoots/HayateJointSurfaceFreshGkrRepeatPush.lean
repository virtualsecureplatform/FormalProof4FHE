module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatCheck

@[expose] public section
/-! Append the actual request index, powers and scalar, and advance to the next repetition. -/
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
theorem RepeatState.push_ticket
    (st : RepeatState ra idx seen mem)
    (weights₀ : mem (.localSlot 12) = .vector pw)
    (sample : mem (.localSlot 14) = sexticCell u₀)
    (bound : idx + 1 < 2^64) (calls : RepeatMethods machine rep layer cub)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 82 post stop (some 23) mem start) :
    ∃ mid m, SameSession start mid [] ∧
      RepeatState ra (idx+1) (seen ++ [ticketCell ra.request pw u₀]) m ∧
      Resumes machine 82 post stop (some 1) m mid := by
  have wire : Wired 82 23 mem [localPointer 6,ticketCell ra.request pw u₀] repeatKeep := by
    rw [←overwrite st.request,←overwrite weights₀,←overwrite sample]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨mid,m,q,r,_,after,saved,sent,⟨read,rfl⟩,changed,issued,closed,rfl,tail⟩ :=
    ran.record (d := 42) (fn := 2546) (pc := some 25) calls.push (by decide +kernel)
      (fun _ => rfl) wire
  have current := (saved.slot_eq (by decide)).trans st.tickets
  rw [sent,localPointer,pushSources,Addr.load,current] at read
  let tickets := Datum.vector (seen ++ [ticketCell ra.request pw u₀])
  have result : (⟨.tuple [],[.update (.arg 0) tickets]⟩ : Reply) = r := Option.some.inj read
  subst r
  have wrote : replace (taken 82 23 mem) (.localSlot 6) tickets = after := Option.some.inj changed
  subst after
  let m₀ := replace (replace (taken 82 23 mem) (.localSlot 6) tickets) (.localSlot 42) (.tuple [])
  have held : SavedSlots [1,2,3,4,5,7] mem m₀ :=
    ((saved.thin (other := [1,2,3,4,5,7]) (by decide)).write _ (by decide)).write _ (by decide)
  have atIndex := (held.slot_eq (by decide)).trans st.current
  obtain ⟨post₀,ops,more⟩ :=
    tail.discard_slot (d := 13) (k := 27) (ty := 1472) (dropId := 1043) (unwind := 13) clean rfl
  have next : post₀ (.localSlot 7) = .bits (nextLane idx) :=
    ops.extract (lo := 3) (len := 1) atIndex (by decide +kernel)
      (by intro _ h; rw [←overwrite h];rfl)
  rw [next_lane bound] at next
  have keep := (ops.kept (keep := [1,2,3,4,5,6]) (by decide +kernel)).write
    (d := 13) .vacant (by decide)
  have live := (held.thin (other := [1,2,3,4,5]) (by decide)).trans (keep.thin (by decide))
  obtain ⟨_,done₀,rest⟩ := more.local_step (pc := some 1)
    (test := SavedSlots repeatKeep (replace post₀ (.localSlot 13) .vacant)) (by
      intro _ _
      exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  refine ⟨_,_,⟨issued,closed⟩,RepeatState.kept ?_ done₀,rest⟩
  exact ⟨⟨(live.slot_eq (by decide)).trans st.tx,(live.slot_eq (by decide)).trans st.request,
    (live.slot_eq (by decide)).trans st.cfg,(live.slot_eq (by decide)).trans st.counts,
    (live.slot_eq (by decide)).trans st.top,st.data.kept live,st.mults.kept live,st.evals.kept live⟩,
    keep.slot_eq (by decide),next⟩

theorem RepeatState.done
    (st : RepeatState ra idx seen mem)
    (ran : Resumes lib 82 post y (some 7) mem x) :
    post (.localSlot 0) = ticketsResult seen ∧ y = x :=
  ran.returns_value rfl (by rw [←overwrite st.tickets];rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
