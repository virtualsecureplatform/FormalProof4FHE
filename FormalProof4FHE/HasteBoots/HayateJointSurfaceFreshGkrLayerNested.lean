module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerEntry

@[expose] public section
/-! Return the cubic result to its caller while preserving the weights and proof. -/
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
theorem cubic_branch
    (result : mem (.localSlot 48) = cubicResult rhos claim)
    (ran : Resumes lib 83 post y (some 30) mem x) :
    ∃ m, SavedSlots (28::layerKeep) mem m ∧ m (.localSlot 44) = .vector rhos ∧
      m (.localSlot 45) = sexticCell claim ∧
      Resumes lib 83 post y (some 35) m x := by
  obtain ⟨m₁,⟨left,e⟩,tail⟩ := ran.local_step (pc := some 31)
    (test := fun m => SavedSlots (28::layerKeep) mem m ∧
      m (.localSlot 47) = okValue 1118 (.tuple [.vector rhos,sexticCell claim])) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m₂,⟨middle,f⟩,next⟩ := tail.local_step (pc := some 32)
    (test := fun m => SavedSlots (28::layerKeep) m₁ m ∧
      m (.localSlot 47) = okValue 1118 (.tuple [.vector rhos,sexticCell claim])) (by
      intro _ _
      rw [←overwrite e]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨_,⟨right,out,claim₀⟩,rest⟩ := next.local_step (pc := some 35)
    (test := fun m => SavedSlots (28::layerKeep) m₂ m ∧
      m (.localSlot 44) = .vector rhos ∧
      m (.localSlot 45) = sexticCell claim) (by
      intro _ _
      rw [←overwrite f]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩)
  exact ⟨_,(left.trans middle).trans right,out,claim₀,rest⟩

theorem LayerState.cubics
    (st : LayerState la mem)
    (weight₀ : mem (.localSlot 28) = .vector weights)
    (start₀ : mem (.localSlot 29) = sexticCell claim)
    (calls : LayerMethods machine tree cub layer)
    (check : CheckedCubics machine (la.index+1) la.polys read₀)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 83 post stop (some 24) mem start) (ok : passed 83 post) :
    ∃ mid m ops rhos out, SameSession start mid ops ∧ LayerState la m ∧
      m (.localSlot 28) = .vector weights ∧ m (.localSlot 44) = .vector rhos ∧
      m (.localSlot 45) = sexticCell out ∧ read₀ claim ops rhos out ∧
      Resumes machine 83 post stop (some 35) m mid := by
  obtain ⟨_,_,s₁,save,tx,len,slice,tail⟩ := st.borrow_polys calls ran
  have wire := LayerState.cubic_wire tx len slice ((save.slot_eq (by decide)).trans start₀)
  obtain ⟨_,_,ev,_,call,rest⟩ := tail.child_call (k := 89) (d := 48) (pc := some 30)
    (by decide +kernel) (fun _ => rfl)
  have pass := call.passed_body (cubic_success clean rest ok)
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  have prev := (save.slot_eq List.mem_cons_self).trans weight₀
  have current := st.kept (save.thin (by simp))
  obtain ⟨_,_,frame⟩ := call.frame
  obtain ⟨args,claim₀⟩ :=
    (current.kept (live.thin (by simp))).toLayerInput.cubic_entry sent check.1 frame.size
  obtain ⟨ops,_,_,s₂,ret,log⟩ := check.2 _ _ _ _ _ _ _ _ _ _ _ frame pass args claim₀
  have held := call.writer (id := la.id) rfl (by rw [sent];rfl) live (by decide)
  obtain ⟨_,kept,values,term,out⟩ := cubic_branch (call.stored.trans ret) rest
  have same := (kept.slot_eq List.mem_cons_self).trans ((held.slot_eq List.mem_cons_self).trans prev)
  obtain ⟨r,save₀⟩ := held
  exact ⟨_,_,_,_,_,s₁.join s₂,current.across
    ⟨r,(save₀.trans kept).thin (by simp)⟩,same,values,term,log,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
