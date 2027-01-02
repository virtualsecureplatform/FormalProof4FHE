module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDraw

@[expose] public section
/-! Identify the tuple hash challenge, powers and both slices supplied to tuple_values. -/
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
theorem DrawInput.hash
    (st : DrawInput tr ptr n rows mem)
    (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 0) mem start) :
    ∃ mid m ns pw, SameSession start mid (Feedback.coin tupleHash ns) ∧ DrawInput tr ptr n rows m ∧
      draw.powers n (drawnCell ns) = some pw ∧ m (.localSlot 9) = .vector pw ∧
      Resumes machine 88 post stop (some 4) m mid := by
  have tx := st.tx
  have wire : Wired 88 0 mem [.pointer tr none,labelArg 37 tupleHash] drawKeep := by
    rw [←overwrite tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 37)).load (taken 88 0 mem) =
      some (.array (encode tupleHash)) := by rw [←overwrite tx]; rfl
  obtain ⟨_,ns₀,draw₀,tail⟩ := ran.coin (d := 4) (fn := 906) (pc := some 2)
    calls.first (by decide +kernel) (fun _ => rfl) wire name
  have keep := wire.saved.write (d := 4) (drawnCell ns₀) (by decide)
  let m := replace (taken 88 0 mem) (.localSlot 4) (drawnCell ns₀)
  have size : m (.localSlot 2) = .bits n := (keep.slot_eq (by decide)).trans st.columns
  have req : Wired 88 2 m [.bits n,drawnCell ns₀] drawKeep := by
    have sample : m (.localSlot 4) = drawnCell ns₀ := rfl
    rw [←overwrite size,←overwrite sample]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,held,read,same,_,rest⟩ :=
    tail.read (d := 9) (fn := 2923) (pc := some 4) calls.powers (by decide +kernel)
      (fun _ => rfl) req
  rw [DrawOperations.hash] at read
  obtain ⟨pw,powers,h⟩ := Option.bind_eq_some_iff.mp read
  cases h
  exact ⟨_,_,_,_,draw₀.silent same,st.kept (keep.trans (held.write (d := 9) (.vector pw)
    (by decide))),powers,root_eq ..,rest⟩

theorem DrawInput.views
    (st : DrawInput tr ptr n rows mem) (weights₀ : mem (.localSlot 9) = .vector pw)
    (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 4) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (9::drawKeep) mem m ∧
      m (.localSlot 13) = endView ptr rows ∧ m (.localSlot 15) = localView 9 pw ∧
      Resumes machine 88 post stop (some 6) m mid := by
  obtain ⟨_,locals⟩ := ran.locals
  obtain ⟨m,save,eq,_⟩ := front_suffix (off := 4) (keep := (9::drawKeep)) locals (by decide +kernel)
  have p := (save.slot_eq (by decide)).trans st.view
  have step₀ := front_step (i := 88) (j := 4) (off := 4)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 13) (a := 45660) (b := 11274) (c := 533) (e := 22114) p)
  have wire := eq.trans step₀
  have sent : Wired 88 4 mem [localPointer 9] (9::drawKeep) ∧
      taken 88 4 mem (.localSlot 13) = endView ptr rows := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,wire]
    · rfl
    · exact save.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    rfl
  obtain ⟨call,kept⟩ := sent
  obtain ⟨_,clock,rest⟩ := ran.vector_slice (d := 15) (fn := 509) (pc := some 6)
    (xs := pw) calls.weights (by decide +kernel) (fun _ => rfl) call
    (by rw [Addr.load,(call.saved.slot_eq (by decide)).trans weights₀];rfl)
  exact ⟨_,_,clock,call.saved.write (d := 15) (localView 9 pw) (by decide),kept,root_eq ..,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
