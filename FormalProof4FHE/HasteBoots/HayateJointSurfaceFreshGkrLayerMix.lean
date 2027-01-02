module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerValues

@[expose] public section
/-! Draw alpha and recover both the combination weights and initial cubic claim. -/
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
theorem LayerState.alpha
    (args : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 16) mem start) :
    ∃ mid m ns, SameSession start mid (Feedback.coin alphaLabel ns) ∧ LayerState la m ∧
      m (.localSlot 23) = drawnCell ns ∧ Resumes machine 83 post stop (some 18) m mid := by
  have wire : Wired 83 16 mem [allocated la.id,labelArg 124 alphaLabel] layerKeep := by
    rw [←overwrite args.tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 124)).load (taken 83 16 mem) =
      some (.array (encode alphaLabel)) := by rw [←overwrite args.tx]; rfl
  obtain ⟨_,ns,draw,tail⟩ := ran.coin (d := 23) (fn := 906) (pc := some 18)
    calls.alpha (by decide +kernel) (fun _ => rfl) wire name
  exact ⟨_,_,_,draw,args.kept (wire.saved.write (d := 23) (drawnCell ns) (by decide)),
    root_eq ..,tail⟩

theorem LayerState.mix
    (args : LayerState la mem) (sample : mem (.localSlot 23) = drawnCell ns)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 18) mem start) :
    ∃ mid m ys total, SameSession start mid [] ∧ LayerState la m ∧
      layer.combine la.claims (drawnCell ns) = some (ys,total) ∧
      m (.localSlot 28) = .vector ys ∧ m (.localSlot 29) = sexticCell total ∧
      Resumes machine 83 post stop (some 24) m mid := by
  obtain ⟨_,locals⟩ := ran.locals
  obtain ⟨m,save,eq,_⟩ := front_suffix (off := 5) (keep := (23::layerKeep)) locals (by decide +kernel)
  have p := (save.slot_eq (by decide)).trans args.cur
  have step₀ := front_step (i := 83) (j := 18) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 31) (a := 41077) (b := 22418) (c := 533) (e := 50938) p)
  have wire := eq.trans step₀
  have alpha := (save.slot_eq List.mem_cons_self).trans sample
  have call : Wired 83 18 mem [endView la.values la.claims,drawnCell ns] layerKeep := by
    constructor <;> rw [taken,wire,←overwrite alpha]
    · rfl
    exact (save.thin (by simp)).trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m₁,v,held,read,same,_,rest⟩ :=
    ran.read (d := 30) (fn := 2553) (pc := some 20) calls.mix (by decide +kernel)
      (fun _ => rfl) call
  have cell := (args.claims.saved held).read
  simp only [LayerOperations.mix,endView,vector_view cell,Option.bind_eq_bind,
    Option.bind_some] at read
  obtain ⟨⟨ys,total⟩,checked,ret⟩ := Option.bind_eq_some_iff.mp read
  cases ret
  let m₂ := replace m₁ (.localSlot 30) (.tuple [.vector ys,sexticCell total])
  obtain ⟨_,⟨live,w,c⟩,tail⟩ := rest.local_step (pc := some 24)
    (test := fun m => SavedSlots layerKeep m₂ m ∧
      m (.localSlot 28) = .vector ys ∧ m (.localSlot 29) = sexticCell total) (by
      intro _ _
      have mask := (held.slot_eq (by decide)).trans args.mask
      unfold m₂
      rw [←overwrite mask]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩)
  have now : SavedSlots layerKeep mem m₂ := held.write _ (by decide)
  exact ⟨_,_,_,_,same,args.kept (now.trans live),checked,w,c,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
