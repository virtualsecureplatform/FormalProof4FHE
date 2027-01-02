module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerEmit

@[expose] public section
/-! Keep the same challenge through the coordinate and interpolation inputs. -/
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
def layerFoldKeep := 102::layerLate

theorem layer_rhos
    (draw : mem (.localSlot 44) = .vector rhos)
    (sample : mem (.localSlot 102) = drawnCell ns)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 59) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots layerFoldKeep mem m ∧
      m (.localSlot 109) = drawnCell ns ∧ m (.localSlot 111) = localView 44 rhos ∧
      Resumes machine 83 post stop (some 60) m mid := by
  have sent : Wired 83 59 mem [localPointer 44] layerFoldKeep ∧
      taken 83 59 mem (.localSlot 109) = drawnCell ns := by
    rw [←overwrite sample]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  obtain ⟨call,kept⟩ := sent
  obtain ⟨_,clock,rest⟩ := ran.vector_slice (d := 111) (fn := 509) (pc := some 60)
    (xs := rhos) calls.rhos (by decide +kernel) (fun _ => rfl) call
    (by rw [Addr.load,(call.saved.slot_eq (by decide)).trans draw];rfl)
  exact ⟨_,_,clock,call.saved.write (d := 111) (localView 44 rhos) (by decide),kept,root_eq ..,rest⟩

theorem layer_coordinate
    (draw : mem (.localSlot 44) = .vector rhos)
    (sample : mem (.localSlot 109) = drawnCell ns)
    (view : mem (.localSlot 111) = localView 44 rhos)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 60) mem start) :
    ∃ mid m ys, SameSession start mid [] ∧ SavedSlots layerFoldKeep mem m ∧
      tree.coordinate (drawnCell ns) rhos = some ys ∧ m (.localSlot 108) = .vector ys ∧
      Resumes machine 83 post stop (some 61) m mid := by
  have first : front 83 60 mem = lastFront 83 60 0 mem := rfl
  have step₀ := front_step (i := 83) (j := 60) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 110) (a := 67046) (b := 22418) (c := 533) (e := 67045) view)
  have eq := first.trans step₀
  have wire : Wired 83 60 mem [drawnCell ns,localView 44 rhos] layerFoldKeep := by
    constructor <;> rw [taken,eq,←overwrite sample]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  exact ran.coordinate calls.coordinate (by decide +kernel) (fun _ => rfl) wire (by decide)
    (local_vector_view ((wire.saved.slot_eq (by decide)).trans draw))

theorem LayerState.evals
    (st : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 61) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (108::layerFoldKeep) mem m ∧
      m (.localSlot 116) = endView (layerPairs la.proof) la.pairs ∧
      Resumes machine 83 post stop (some 63) m mid := by
  have wire : Wired 83 61 mem [.pointer (layerPairs la.proof) none] (108::layerFoldKeep) := by
    rw [←overwrite st.proof]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,clock,rest⟩ := ran.vector_slice (d := 116) (fn := 910) (pc := some 63)
    calls.evals (by decide +kernel) (fun _ => rfl) wire
    (st.toLayerInput.pairs_read.saved wire.saved).read
  exact ⟨_,_,clock,wire.saved.write (d := 116) (endView (layerPairs la.proof) la.pairs) (by decide),
    root_eq ..,rest⟩

theorem LayerState.interpolate
    (st : LayerState la mem)
    (sample : mem (.localSlot 102) = drawnCell ns)
    (view : mem (.localSlot 116) = endView (layerPairs la.proof) la.pairs)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 63) mem start) :
    ∃ mid m ws, SameSession start mid [] ∧ SavedSlots (108::layerFoldKeep) mem m ∧
      tree.interpolate la.pairs (drawnCell ns) = some ws ∧ m (.localSlot 114) = .vector ws ∧
      Resumes machine 83 post stop (some 65) m mid := by
  have first : front 83 63 mem = lastFront 83 63 0 mem := rfl
  have step₀ := front_step (i := 83) (j := 63) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 115) (a := 67050) (b := 31297) (c := 533) (e := 67049) view)
  have eq := first.trans step₀
  have wire : Wired 83 63 mem [endView (layerPairs la.proof) la.pairs,drawnCell ns]
      (108::layerFoldKeep) := by
    constructor <;> rw [taken,eq,←overwrite sample]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  exact ran.interpolate calls.interpolate (by decide +kernel) (fun _ => rfl) wire (by decide)
    st.toLayerInput.pairs_read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
