module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubicTotal

@[expose] public section
/-! Rule out the recurrence error and recover equality with the current claim. -/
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
theorem cubic_mismatch (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 89 post y (some 13) mem x) (ok : passed 89 post) : False := by
  obtain ⟨m,ops,tail⟩ :=
    ran.discard_slot (d := 5) (k := 15) (ty := 1472) (dropId := 1043) (unwind := 6) clean rfl
  obtain ⟨ret,_⟩ := tail.returns_value (v := m (.localSlot 0)) rfl rfl
  have written : m (.localSlot 0) = .data 1119 (some 1) [.data 770 (some 1) []] := by
    obtain ⟨_,hit,run⟩ := ops
    cases hit
    cases run
    rfl
  have tag := ok rfl
  rw [ret,written] at tag
  cases tag

theorem CubicState.compare
    (st : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (src : mem (.localSlot 12) = .pointer (sliceEntry ptr polys idx) none)
    (sum₀ : mem (.localSlot 18) = sexticCell update)
    (calls : CubicMethods machine alg) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 89 post stop (some 11) mem start) (ok : passed 89 post) :
    ∃ mid m, SameSession start mid [] ∧ CubicState tr ptr layer₀ polys idx rhos claim m ∧
      m (.localSlot 12) = .pointer (sliceEntry ptr polys idx) none ∧
      alg.different (sexticCell update) (sexticCell claim) = some false ∧
      Resumes machine 89 post stop (some 14) m mid := by
  have wire : Wired 89 11 mem [localPointer 18,localPointer 4] (18::12::cubicKeep) :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,live,read,same,_,rest⟩ :=
    ran.read (d := 16) (fn := 921) (pc := some 12) calls.compare (by decide +kernel)
      (fun _ => rfl) wire
  have left := (live.slot_eq (by decide)).trans sum₀
  have right := (live.slot_eq (by decide)).trans st.value
  simp only [CubicOperations.compare,localPointer,borrowOne,Addr.load,left,right,sexticCell,
    Datum.present,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨bit,diff,ret⟩ := Option.bind_eq_some_iff.mp read
  cases ret
  cases bit
  · obtain ⟨_,kept,tail⟩ := rest.local_step (pc := some 14)
      (test := SavedSlots (12::cubicKeep) m) (by
        intro _ _
        exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
    have saved := (live.thin (by simp)).trans kept
    exact ⟨_,_,same,st.kept (saved.thin (by simp)),
      (saved.slot_eq List.mem_cons_self).trans src,diff,tail⟩
  obtain ⟨_,_,tail⟩ := rest.local_step (pc := some 13) (test := fun _ => True) (by
    intro _ _
    exact ⟨_,rfl,trivial⟩)
  exact (cubic_mismatch clean tail ok).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
