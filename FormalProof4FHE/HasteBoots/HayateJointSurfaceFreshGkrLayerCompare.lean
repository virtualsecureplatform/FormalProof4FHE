module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerProducts

@[expose] public section
/-! Force the unmasked final check and exclude the layer error exit. -/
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
theorem LayerState.multiply
    (st : LayerState la mem)
    (e : mem (.localSlot 61) = sexticCell eq₀) (p : mem (.localSlot 67) = sexticCell prod)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 47) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ SavedSlots layerLate mem m ∧
      layer.multiply (sexticCell eq₀) (sexticCell prod) = some v ∧
      m (.localSlot 60) = sexticCell v ∧
      Resumes machine 83 post stop (some 51) m mid := by
  have wire : Wired 83 47 mem [sexticCell eq₀,sexticCell prod] layerLate := by
    rw [←overwrite e,←overwrite p]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,_,live,read,same,_,rest⟩ :=
    ran.read (d := 60) (fn := 234) (pc := some 48) calls.mul (by decide +kernel)
      (fun _ => rfl) wire
  rw [LayerOperations.mul] at read
  obtain ⟨v,mul,h⟩ := Option.bind_eq_some_iff.mp read
  cases h
  obtain ⟨_,⟨kept,res⟩,tail⟩ := rest.local_step (pc := some 51)
    (test := fun after => SavedSlots layerLate m after ∧ after (.localSlot 60) = sexticCell v) (by
      intro _ _
      have mask := (live.slot_eq (by decide)).trans st.mask
      rw [←overwrite mask]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,_,_,same,live.trans kept,mul,res,tail⟩

theorem layer_mismatch (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 83 post y (some 55) mem x) (ok : passed 83 post) : False := by
  obtain ⟨m,ops,tail⟩ :=
    ran.discard_slot (d := 44) (k := 57) (ty := 1472) (dropId := 1043) (unwind := 22) clean rfl
  have failed : tagOrBits (m (.localSlot 0)) = some 1 := by
    obtain ⟨_,hit,run⟩ := ops
    cases hit
    cases run
    rfl
  obtain ⟨_,_,_,run⟩ := tail
  exact no_failed_cleanup run clean (by decide) ok rfl layer_cleanup (by decide +kernel) failed

theorem LayerState.compare
    (left₀ : mem (.localSlot 60) = sexticCell expected)
    (right₀ : mem (.localSlot 45) = sexticCell out)
    (calls : LayerMethods machine tree cub layer) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 83 post stop (some 51) mem start) (ok : passed 83 post) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots layerLate mem m ∧
      cub.different (sexticCell expected) (sexticCell out) = some false ∧
      Resumes machine 83 post stop (some 56) m mid := by
  have wire : Wired 83 51 mem [localPointer 60,localPointer 45] (60::layerLate) :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,live,read,same,_,rest⟩ :=
    ran.read (d := 87) (fn := 921) (pc := some 53) calls.compare (by decide +kernel)
      (fun _ => rfl) wire
  have left := (live.slot_eq (by decide)).trans left₀
  have right := (live.slot_eq (by decide)).trans right₀
  simp only [CubicOperations.compare,localPointer,borrowOne,Addr.load,left,right,sexticCell,
    Datum.present,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨bit,diff,ret⟩ := Option.bind_eq_some_iff.mp read
  cases ret
  cases bit
  · obtain ⟨_,kept,tail⟩ := rest.local_step (pc := some 56)
      (test := SavedSlots layerLate m) (by
        intro _ _
        exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
    exact ⟨_,_,same,(live.thin (by simp)).trans kept,diff,tail⟩
  obtain ⟨_,_,tail⟩ := rest.local_step (pc := some 55) (test := fun _ => True) (by
    intro _ _
    exact ⟨_,rfl,trivial⟩)
  exact (layer_mismatch clean tail ok).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
