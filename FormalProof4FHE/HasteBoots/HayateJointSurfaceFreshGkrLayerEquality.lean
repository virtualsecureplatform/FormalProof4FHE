module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerNested

@[expose] public section
/-! Recover the two inputs to the layer equality from calls 35 and 39. -/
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
def layerLate := 28::44::45::layerKeep

theorem Resumes.layer_binary
    (ran : Resumes machine i post stop (some j) mem start)
    (method : Records machine i j (quietRead (layerBinary apply₀)))
    (sig : producer i j = some (d,fn)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [c₀,arg] keep) (fresh : d ∉ keep)
    (left : borrowSlice (taken i j mem) c₀ = some pts)
    (right : borrowSlice (taken i j mem) arg = some xs) :
    ∃ mid m v, SameSession start mid [] ∧ SavedSlots keep mem m ∧
      apply₀ pts xs = some v ∧ m (.localSlot d) = sexticCell v ∧
      Resumes machine i post stop pc m mid := by
  obtain ⟨_,_,v,live,got,same,rfl,tail⟩ := ran.read method sig next wire
  rw [layerBinary,left,right,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_bind,Option.bind_some] at got
  obtain ⟨ys,result,h⟩ := Option.bind_eq_some_iff.mp got
  cases h
  exact ⟨_,_,_,same,live.write _ fresh,result,root_eq ..,tail⟩

theorem local_vector_view (data : mem (.localSlot slot) = .vector xs) :
    borrowSlice mem (localView slot xs) = some xs := by
  apply vector_view
  rw [Addr.load,data]
  rfl

theorem LayerState.draws
    (st : LayerState la mem) (draw : mem (.localSlot 44) = .vector rhos)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 35) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots layerLate mem m ∧
      m (.localSlot 62) = endView la.point la.coords ∧ m (.localSlot 64) = localView 44 rhos ∧
      Resumes machine 83 post stop (some 39) m mid := by
  obtain ⟨_,locals⟩ := ran.locals
  obtain ⟨m,save,eq,_⟩ := front_suffix (off := 7) (keep := layerLate) locals (by decide +kernel)
  have p := (save.slot_eq (by decide)).trans st.pt
  have step₀ := front_step (i := 83) (j := 35) (off := 7)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 62) (a := 41076) (b := 22418) (c := 533) (e := 51315) p)
  have wire := eq.trans step₀
  have sent : Wired 83 35 mem [localPointer 44] layerLate ∧
      taken 83 35 mem (.localSlot 62) = endView la.point la.coords := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,wire]
    · rfl
    · exact save.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    rfl
  obtain ⟨call,kept⟩ := sent
  obtain ⟨_,clock,rest⟩ := ran.vector_slice (d := 64) (fn := 509) (pc := some 39)
    (xs := rhos) calls.draws (by decide +kernel) (fun _ => rfl) call
    (by rw [Addr.load,(call.saved.slot_eq (by decide)).trans draw];rfl)
  exact ⟨_,_,clock,call.saved.write (d := 64) (localView 44 rhos) (by decide),kept,root_eq ..,rest⟩

theorem LayerState.equality
    (st : LayerState la mem) (draw : mem (.localSlot 44) = .vector rhos)
    (pt : mem (.localSlot 62) = endView la.point la.coords)
    (view : mem (.localSlot 64) = localView 44 rhos)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 39) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ SavedSlots layerLate mem m ∧
      layer.equality la.coords rhos = some v ∧ m (.localSlot 61) = sexticCell v ∧
      Resumes machine 83 post stop (some 42) m mid := by
  have first : front 83 39 mem = lastFront 83 39 0 mem := rfl
  have step₀ := front_step (i := 83) (j := 39) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 63) (a := 51319) (b := 22418) (c := 533) (e := 57864) view)
  have eq := first.trans step₀
  have wire : Wired 83 39 mem [endView la.point la.coords,localView 44 rhos] layerLate := by
    constructor <;> rw [taken,eq,←overwrite pt]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  exact ran.layer_binary (fn := 2558) calls.equality (by decide +kernel) (fun _ => rfl) wire
    (by decide) (vector_view (st.points.saved wire.saved).read)
    (local_vector_view ((wire.saved.slot_eq (by decide)).trans draw))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
