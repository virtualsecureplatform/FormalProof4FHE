module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayersViews

@[expose] public section
/-! Build the next layer's isolated inputs from the indexed proof and the loop locals. -/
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
def nextLayerArgs (id idx : Nat) (proof : Addr) (polys pairs pts cur : List Datum) : LayerArgs :=
  ⟨2*id+1,migrate push proof,migrate push (.root (.localSlot 5)),migrate push (.root (.localSlot 6)),
    idx,polys,pairs,pts,cur⟩

theorem LayersState.layer_entry
    (st : LayersState id ptr layers idx seen pts cur mem)
    (row : layers[idx]? = some (layerData polys pairs))
    (fixed : value push (layerData polys pairs) = layerData polys pairs)
    (points : value push (.vector pts) = .vector pts)
    (claims : value push (.vector cur) = .vector cur)
    (request : xs = layerArgs id idx (sliceEntry ptr layers idx) pts cur)
    (size : xs.length = (sourceBody 83).arity) :
    LayerInput (nextLayerArgs id idx (sliceEntry ptr layers idx) polys pairs pts cur)
      (enter 83 mem xs) := by
  have src : (sliceEntry ptr layers idx).load mem = some (layerData polys pairs) := by
    rw [slice_entry_load st.table.read,row]
    rfl
  have a : (Addr.root (.localSlot 5)).load mem = some (.vector pts) := by
    rw [Addr.load,st.points];rfl
  have b : (Addr.root (.localSlot 6)).load mem = some (.vector cur) := by
    rw [Addr.load,st.claims];rfl
  refine ⟨?_,?_,?_,?_,?_,?_,⟨outer_enter src fixed _ _,push_diff (ptr := sliceEntry ptr layers idx)
    st.table.separate⟩,⟨outer_enter a points _ _,push_diff (ptr := .root (.localSlot 5)) nofun⟩,
    ⟨outer_enter b claims _ _,push_diff (ptr := .root (.localSlot 6)) nofun⟩⟩
  · exact MachineCode.arg (k := 0) (v := allocated id) size (by rw [request];rfl)
  · exact MachineCode.arg (k := 1) (v := .bits idx) size (by rw [request];rfl)
  · exact MachineCode.arg (k := 2) (v := .pointer (sliceEntry ptr layers idx) none)
      size (by rw [request];rfl)
  · exact MachineCode.arg (k := 3) (v := localView 5 pts) size (by rw [request];rfl)
  · exact MachineCode.arg (k := 4) (v := localView 6 cur) size (by rw [request];rfl)
  exact MachineCode.arg (k := 5) (v := unmasked) size (by rw [request];rfl)

theorem LayersState.invoke
    (st : LayersState id ptr layers idx seen pts cur mem)
    (row : layers[idx]? = some (layerData polys pairs))
    (fixed : value push (layerData polys pairs) = layerData polys pairs)
    (points : value push (.vector pts) = .vector pts)
    (claims : value push (.vector cur) = .vector cur)
    (calls : LayersMethods machine) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 70 post stop (some 12) mem start) (ok : passed 70 post) :
    ∃ mid fuel depth heap xs inner ans y m, SameSession start mid [] ∧
      Frame machine fuel depth 83 mid heap xs inner ans y ∧ passed 83 inner ∧
      LayerInput (nextLayerArgs id idx (sliceEntry ptr layers idx) polys pairs pts cur)
        (enter 83 heap xs) ∧ LayersState id ptr layers idx seen pts cur m ∧
      m (.localSlot 20) = ans.value ∧ Resumes machine 70 post stop (some 17) m y := by
  obtain ⟨_,a,tx,num,pos,t₁⟩ := st.position ran
  obtain ⟨_,_,s₂,k₂,src,view,t₂⟩ := a.point_view pos calls t₁
  obtain ⟨_,_,s₃,k₃,pt,w,t₃⟩ := (a.kept (k₂.thin (by decide))).claims_view view calls t₂
  have held := k₂.trans (k₃.thin (by decide))
  have before := a.kept (held.thin (by decide))
  have wire := before.layer_wire ((held.slot_eq (by decide)).trans tx)
    ((held.slot_eq (by decide)).trans num) ((k₃.slot_eq (by decide)).trans src) pt w
  obtain ⟨_,_,ev,_,call,rest⟩ := t₃.child_call (k := 83) (d := 20) (pc := some 17)
    (by decide +kernel) (fun _ => rfl)
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,frame⟩ := call.frame
  have args := (before.kept live).layer_entry row fixed points claims sent frame.size
  have across := call.writer (id := id) rfl (by rw [sent];rfl) live (by decide)
  exact ⟨_,_,_,_,_,_,_,_,_,s₂.silent s₃,frame,call.passed_body (layer_success clean rest ok),
    args,before.across across,call.stored,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
