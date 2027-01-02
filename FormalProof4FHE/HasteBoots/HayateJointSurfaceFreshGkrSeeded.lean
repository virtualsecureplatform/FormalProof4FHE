module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrInterpolate

@[expose] public section
/-! Recover both vectors returned by begin_tree and its exact session history. -/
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
theorem seed_values_wire (slice : mem (.localSlot 2) = endView ptr top)
    (mu : mem (.localSlot 10) = drawnCell ns) :
    Wired 69 6 mem [endView ptr top,drawnCell ns] [15] := by
  let m := replace (replace (replace (replace mem (.localSlot 17) .vacant)
    (.localSlot 16) .vacant) (.localSlot 20) .vacant) (.localSlot 21) .vacant
  have h : m (.localSlot 2) = endView ptr top := slice
  have first : Loop.Wiring.front 69 6 mem = lastFront 69 6 4 m := rfl
  have step₀ := front_step (i := 69) (j := 6) (off := 4)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 21) (a := 50722) (b := 31297) (c := 533) (e := 57694) h)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq] <;> unfold m <;> rw [←overwrite mu]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem SeedMethods.seed
    (methods : SeedMethods machine tree)
    (frame : Frame machine fuel depth 69 start mem xs post ans stop)
    (tx : enter 69 mem xs (.localSlot 1) = .pointer tr none)
    (view : enter 69 mem xs (.localSlot 2) = endView ptr top)
    (row : OuterRead ptr (.vector top) (enter 69 mem xs)) :
    ∃ ops, SameSession start stop ops ∧ SeedLog tree top ops ans.value := by
  obtain ⟨_,m,bytes,ns,printed,same,slice,cell,mu,run⟩ :=
    methods.start_tree tx view row (Frame.resumes frame)
  have wire : Wired 69 4 m [drawnCell ns,localView 26 []] [2,10] := by
    rw [←overwrite mu]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have empty : borrowSlice (taken 69 4 m) (localView 26 []) = some [] := by
    rw [←overwrite mu]; rfl
  obtain ⟨_,m₁,pt,clock,save,first,point,more⟩ :=
    run.coordinate (d := 15) (pc := some 6) methods.point (by decide +kernel)
      (fun _ => rfl) wire (by decide) empty
  have use := seed_values_wire ((save.slot_eq (by decide)).trans slice)
    ((save.slot_eq (by decide)).trans mu)
  obtain ⟨_,m₂,cur,silent,keep,second,values,tail⟩ :=
    more.interpolate (d := 20) (pc := some 8) methods.values (by decide +kernel)
      (fun _ => rfl) use (by decide) (cell.saved save)
  obtain ⟨returned,rfl⟩ := tail.returns_value (v := .tuple [.vector pt,.vector cur]) rfl (by
    rw [←overwrite ((keep.slot_eq (by decide)).trans point),←overwrite values]; rfl)
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨_,(same.silent clock).silent silent,bytes,ns,pt,cur,printed,rfl,first,second,?_⟩
  rw [←HayateRustUllbcRelocate.back ans.value,←stored,returned]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
