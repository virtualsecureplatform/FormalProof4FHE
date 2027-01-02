module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSeed

@[expose] public section
/-! Bind the submitted pairs and draw the first layer challenge in order. -/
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
theorem SeedMethods.start_tree
    (methods : SeedMethods machine tree)
    (tx : mem (.localSlot 1) = .pointer tr none)
    (view : mem (.localSlot 2) = endView ptr top)
    (row : OuterRead ptr (.vector top) mem)
    (ran : Resumes machine 69 post stop (some 0) mem start) :
    ∃ mid m bytes ns, tree.emit top = some bytes ∧
      SameSession start mid (.append topLabel bytes :: Feedback.coin muLabel ns) ∧
      m (.localSlot 2) = endView ptr top ∧ OuterRead ptr (.vector top) m ∧
      m (.localSlot 10) = drawnCell ns ∧ Resumes machine 69 post stop (some 4) m mid := by
  have wire : Wired 69 0 mem [.pointer tr none,labelArg 27 topLabel,localPointer 2] [1,2] := by
    rw [←overwrite tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 27)).load (taken 69 0 mem) =
      some (.array (encode topLabel)) := by rw [←overwrite tx]; rfl
  obtain ⟨_,_,read,same,rest⟩ := ran.append_read (d := 3) (fn := 1980) (pc := some 2)
    methods.top (by decide +kernel) (fun _ => rfl) wire
  have seen : (Addr.root (.localSlot 2)).load (taken 69 0 mem) = some (endView ptr top) := by
    rw [Addr.load,(wire.saved.slot_eq (by decide)).trans view]
    rfl
  rw [appendSlice,labelArg,localPointer,borrowed_bytes name seen,endView,
    vector_view (row.saved wire.saved).read,Option.bind_some] at read
  let m₀ := replace (taken 69 0 mem) (.localSlot 3) (.tuple [])
  have live : SavedSlots [1,2] mem m₀ := wire.saved.write _ (by decide)
  have tx₀ := (live.slot_eq (by decide)).trans tx
  have call : Wired 69 2 m₀ [.pointer tr none,labelArg 29 muLabel] [2] := by
    rw [←overwrite tx₀]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have label : (Addr.root (.localSlot 29)).load (taken 69 2 m₀) =
      some (.array (encode muLabel)) := by rw [←overwrite tx₀]; rfl
  obtain ⟨_,ns,draw,tail⟩ := rest.coin (d := 10) (fn := 906) (pc := some 4)
    methods.mu (by decide +kernel) (fun _ => rfl) call label
  have save := call.saved.write (d := 10) (drawnCell ns) (by decide)
  exact ⟨_,_,_,_,read,same.join draw,(save.slot_eq (by decide)).trans
    ((live.slot_eq (by decide)).trans view),(row.saved live).saved save,root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
