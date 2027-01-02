module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubicCompare

@[expose] public section
/-! Bind the layer, round and polynomial actually sent at the Rust message site. -/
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
def castIndex (n : Nat) := n % 2^64 % 2^64

theorem CubicState.emit
    (st : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (src : mem (.localSlot 12) = .pointer (sliceEntry ptr polys idx) none)
    (row : polys[idx]? = some poly) (actual : poly.present = some poly)
    (calls : CubicMethods machine alg)
    (ran : Resumes machine 89 post stop (some 14) mem start) :
    ∃ mid m bytes, SameSession start mid [.append cubicLabel bytes] ∧
      CubicState tr ptr layer₀ polys idx rhos claim m ∧
      m (.localSlot 12) = .pointer (sliceEntry ptr polys idx) none ∧
      alg.encode (castIndex layer₀) (castIndex idx) poly = some bytes ∧
      Resumes machine 89 post stop (some 16) m mid := by
  have wire : Wired 89 14 mem [.pointer tr none,labelArg 49 cubicLabel,localPointer 29]
      (12::cubicKeep) := by
    rw [←overwrite st.tx,←overwrite st.layer,←overwrite st.current,←overwrite src]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 49)).load (taken 89 14 mem) =
      some (.array (encode cubicLabel)) := by
    rw [←overwrite st.tx,←overwrite st.layer,←overwrite st.current,←overwrite src]
    rfl
  have data : (Addr.root (.localSlot 29)).load (taken 89 14 mem) =
      some (.tuple [.bits (castIndex layer₀),.bits (castIndex idx),
        .pointer (sliceEntry ptr polys idx) none]) := by
    rw [←overwrite st.tx,←overwrite st.layer,←overwrite st.current,←overwrite src]
    rfl
  obtain ⟨_,_,read,same,rest⟩ :=
    ran.append_read (d := 22) (fn := 2930) (pc := some 16) calls.emit
      (by decide +kernel) (fun _ => rfl) wire
  have line := (st.kept (wire.saved.thin (by simp))).toCubicInput.line row actual
  rw [CubicOperations.send,labelArg,localPointer,borrowed_bytes name data] at read
  have held := wire.saved.write (d := 22) (.tuple []) (by decide)
  refine ⟨_,_,_,same,st.kept (held.thin (by simp)),
    (held.slot_eq List.mem_cons_self).trans src,?_,rest⟩
  simpa only [borrowOne,line,Option.bind_eq_bind,Option.bind_some] using read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
