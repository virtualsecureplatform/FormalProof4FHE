module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerGuard

@[expose] public section
/-! The polynomial count and current point width both equal the layer number. -/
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
theorem LayerState.coords
    (args : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 4) mem start) :
    ∃ mid m, SameSession start mid [] ∧ LayerState la m ∧ la.coords.length < 2^64 ∧
      m (.localSlot 14) = .bits la.coords.length ∧
      Resumes machine 83 post stop (some 7) m mid := by
  obtain ⟨_,locals⟩ := ran.locals
  obtain ⟨m,save,eq,_⟩ := front_suffix (off := 5) (keep := layerKeep) locals (by decide +kernel)
  have p := (save.slot_eq (by decide)).trans args.pt
  have step₀ := front_step (i := 83) (j := 4) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 15) (a := 41076) (b := 22418) (c := 533) (e := 41135) p)
  have wire := eq.trans step₀
  have call : Wired 83 4 mem [endView la.point la.coords] layerKeep := by
    constructor <;> rw [taken,wire]
    · rfl
    exact save.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,same,held,fit,size,rest⟩ :=
    ran.slice_size (d := 14) (fn := 1044) (pc := some 7) calls.point
      (by decide +kernel) (fun _ => rfl) call (by decide)
  exact ⟨_,_,same,args.kept held,fit,size,rest⟩

theorem LayerInput.dimensions
    (args : LayerInput la mem) (bound : la.index+1 < 2^64)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 0) mem start) (ok : passed 83 post) :
    ∃ mid m, SameSession start mid [] ∧ LayerState la m ∧ la.polys.length = la.index+1 ∧
      la.coords.length = la.index+1 ∧ Resumes machine 83 post stop (some 10) m mid := by
  obtain ⟨_,_,same,live,fit,len,tail⟩ := args.size bound calls ran
  obtain ⟨count,_,held,more⟩ := LayerGuard.polys.check tail ok fit bound (by
    rw [←overwrite len,←overwrite live.next]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨_,_,silent,st,fit',dim,rest⟩ := (live.kept held).coords calls more
  obtain ⟨width,_,kept,out⟩ := LayerGuard.coords.check rest ok fit' bound (by
    rw [←overwrite dim,←overwrite st.next]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,_,same.silent silent,st.kept kept,count,width,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
