module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayersGuard

@[expose] public section
/-! Carry the indexed proof reference and both dynamic vector loans to the transition call. -/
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
def layersReady := 21::22::layersKeep

theorem LayersState.point_view
    (st : LayersState id ptr layers idx seen pts cur mem)
    (pos : mem (.localSlot 25) = .bits idx)
    (calls : LayersMethods machine)
    (ran : Resumes machine 70 post stop (some 14) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots layersReady mem m ∧
      m (.localSlot 23) = .pointer (sliceEntry ptr layers idx) none ∧
      m (.localSlot 29) = localView 5 pts ∧ Resumes machine 70 post stop (some 15) m mid := by
  have first : front 70 14 mem = lastFront 70 14 0 mem := rfl
  have step₀ := front_step (i := 70) (j := 14) (off := 0)
    (by intro b hit; cases hit; rfl)
    (entry_borrow (dst := 24) (srcTy := 57736) (sliceTy := 46997)
      (elemTy := 25441) (md := 603) (dstTy := 57769) st.view pos)
  have eq := first.trans step₀
  have sent : Wired 70 14 mem [localPointer 5] layersReady ∧
      taken 70 14 mem (.localSlot 23) = .pointer (sliceEntry ptr layers idx) none := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,eq]
    · rfl
    · exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    rfl
  obtain ⟨wire,data⟩ := sent
  obtain ⟨_,s,rest⟩ := ran.vector_slice (d := 29) (fn := 509) (pc := some 15)
    (xs := pts) calls.points (by decide +kernel) (fun _ => rfl) wire
    (by rw [Addr.load,(wire.saved.slot_eq (by decide)).trans st.points];rfl)
  exact ⟨_,_,s,wire.saved.write (d := 29) (localView 5 pts) (by decide),data,root_eq ..,rest⟩

theorem LayersState.claims_view
    (st : LayersState id ptr layers idx seen pts cur mem)
    (view : mem (.localSlot 29) = localView 5 pts)
    (calls : LayersMethods machine)
    (ran : Resumes machine 70 post stop (some 15) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (23::layersReady) mem m ∧
      m (.localSlot 28) = localView 5 pts ∧ m (.localSlot 33) = localView 6 cur ∧
      Resumes machine 70 post stop (some 16) m mid := by
  have first : front 70 15 mem = lastFront 70 15 0 mem := rfl
  have step₀ := front_step (i := 70) (j := 15) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 28) (a := 41146) (b := 22418) (c := 533) (e := 41145) view)
  have eq := first.trans step₀
  have sent : Wired 70 15 mem [localPointer 6] (23::layersReady) ∧
      taken 70 15 mem (.localSlot 28) = localView 5 pts := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,eq]
    · rfl
    · exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    rfl
  obtain ⟨wire,data⟩ := sent
  obtain ⟨_,s,rest⟩ := ran.vector_slice (d := 33) (fn := 509) (pc := some 16)
    (xs := cur) calls.claims (by decide +kernel) (fun _ => rfl) wire
    (by rw [Addr.load,(wire.saved.slot_eq (by decide)).trans st.claims];rfl)
  exact ⟨_,_,s,wire.saved.write (d := 33) (localView 6 cur) (by decide),data,root_eq ..,rest⟩

def layerArgs (id idx : Nat) (proof : Addr) (pts cur : List Datum) :=
  [allocated id,Datum.bits idx,.pointer proof none,localView 5 pts,localView 6 cur,unmasked]

theorem LayersState.layer_wire
    (st : LayersState id ptr layers idx seen pts cur mem)
    (tx : mem (.localSlot 21) = allocated id) (num : mem (.localSlot 22) = .bits idx)
    (proof₀ : mem (.localSlot 23) = .pointer (sliceEntry ptr layers idx) none)
    (pt : mem (.localSlot 28) = localView 5 pts)
    (view : mem (.localSlot 33) = localView 6 cur) :
    Wired 70 16 mem (layerArgs id idx (sliceEntry ptr layers idx) pts cur) layersKeep := by
  have first : front 70 16 mem = lastFront 70 16 0 mem := rfl
  have step₀ := front_step (i := 70) (j := 16) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 32) (a := 57770) (b := 22418) (c := 533) (e := 51304) view)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq,←overwrite st.mask,←overwrite tx,←overwrite num,
    ←overwrite proof₀,←overwrite pt]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
