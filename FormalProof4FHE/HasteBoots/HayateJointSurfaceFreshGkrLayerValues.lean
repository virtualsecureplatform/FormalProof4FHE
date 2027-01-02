module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerInputs

@[expose] public section
/-! Compare the number of child pairs with the length of the claim slice. -/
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
theorem LayerState.values
    (args : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 10) mem start) (ok : passed 83 post) :
    ∃ mid m, SameSession start mid [] ∧ LayerState la m ∧ la.pairs.length = la.claims.length ∧
      Resumes machine 83 post stop (some 16) m mid := by
  have first : Wired 83 10 mem [.pointer (layerPairs la.proof) none] layerKeep := by
    rw [←overwrite args.proof]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,s₁,len,step⟩ := ran.vector_size (d := 18) (fn := 897) (pc := some 12)
    calls.children (by decide +kernel) (fun _ => rfl) first args.toLayerInput.pairs_read
  let m₀ := replace (taken 83 10 mem) (.localSlot 18) (.bits la.pairs.length)
  have live : SavedSlots layerKeep mem m₀ := first.saved.write _ (by decide)
  have current := args.kept live
  obtain ⟨_,locals⟩ := step.locals
  obtain ⟨m,save,eq,_⟩ := front_suffix (off := 3) (keep := (18::layerKeep)) locals (by decide +kernel)
  have p := (save.slot_eq (by decide)).trans current.cur
  have step₀ := front_step (i := 83) (j := 12) (off := 3)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 21) (a := 41077) (b := 22418) (c := 533) (e := 41146) p)
  have wire := eq.trans step₀
  have call : Wired 83 12 m₀ [endView la.values la.claims] (18::layerKeep) := by
    constructor <;> rw [taken,wire]
    · rfl
    exact save.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,s₂,held,fit,size,rest⟩ :=
    step.slice_size (d := 20) (fn := 1044) (pc := some 14) calls.claims
      (by decide +kernel) (fun _ => rfl) call (by decide)
  have sent : m₀ (.localSlot 18) = .bits la.pairs.length := rfl
  obtain ⟨eq₀,_,kept,out⟩ := LayerGuard.values.check rest ok len fit (by
    rw [←overwrite ((held.slot_eq List.mem_cons_self).trans sent),←overwrite size]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,_,s₁.silent s₂,(current.kept (held.thin (by simp))).kept kept,eq₀,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
