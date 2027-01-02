module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBindPaths

@[expose] public section
/-! Recover bounded Rust width and depth operands at the first comparison with the public helper. -/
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

theorem SixthDegree.walk (degree : SixthDegree origin) (bound : Cells.Boundary lib)
    (top : i < count) (path : Walk lib i pcs origin mem) : SixthDegree mem := by
  induction path with
  | nil => exact degree
  | cons trn _ ih => exact ih (degree.step bound top trn)

theorem BindGeometry.live (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr origin)
    (path : Walk lib (bindFor ver) pcs origin mem)
    (sub : keep.all bindKeep.contains = true) (live : 3 ∈ keep)
    (safe : pcs.all (plainBlock keep (bindFor ver)) = true) :
    RowKept keep ℓ origin mem :=
  row_walk path calls.clean view.root live (fun j _ => (calls.safe j).restrict sub) safe

structure BindState (ver : Entry) (n ℓ : Nat) (ptr : Addr) (depth width : Nat) (m : Heap) : Prop where
  helper : HelperAt ver 3 n ℓ ptr m
  num : Loop.Word m 27 depth
  lanes : Loop.Word m 17 width

theorem BindState.held (st : BindState ver n ℓ ptr num width mem)
    (kept : RowKept bindKeep ℓ mem after) : BindState ver n ℓ ptr num width after :=
  ⟨st.helper.held kept (by decide),
    ⟨(kept.slot_eq (by decide)).trans st.num.1,st.num.2⟩,
    ⟨(kept.slot_eq (by decide)).trans st.lanes.1,st.lanes.2⟩⟩

theorem BindGeometry.operands (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr origin) (degree : SixthDegree origin)
    (run : AcceptsFrom lib (bindFor ver) post 0 origin) :
    ∃ mem num width, BindState ver n ℓ ptr num width mem ∧ SixthDegree mem ∧
      AcceptsFrom lib (bindFor ver) post 64 mem := by
  have rej := bind_errors ver calls.clean
  obtain ⟨m₁,p₁,r₁⟩ := rej.walk (pcs := bindWidth) run (bind_width_path ver).1
  obtain ⟨m₂,p₂,r₂⟩ := rej.walk (pcs := bindDepth) r₁ (bind_depth_path ver).1
  obtain ⟨m₃,p₃,r₃⟩ := rej.walk (pcs := bindHelper) r₂ (bind_helper_path ver).1
  obtain ⟨_,c₂,_⟩ := p₂.uncons
  obtain ⟨_,c₃,_⟩ := p₃.uncons
  obtain ⟨w,lanes⟩ := calls.width_word c₂
  obtain ⟨d,num⟩ := calls.depth_word c₃
  have v₁ := view.held (calls.live view p₁ (keep := [3]) (by decide) (by decide)
    (bind_width_path ver).2) (by decide)
  have s₂ := calls.live v₁ p₂ (keep := [3,17]) (by decide) (by decide) (bind_depth_path ver).2
  have v₂ := v₁.held s₂ (by decide)
  have before : BindState ver n ℓ ptr d w m₂ :=
    ⟨v₂,num,(s₂.slot_eq (by decide)).trans lanes.1,lanes.2⟩
  have s₃ := calls.live v₂ p₃ (keep := bindKeep) (by decide) (by decide) (bind_helper_path ver).2
  exact ⟨m₃,d,w,before.held s₃,degree.walk calls.boundary rej.top
    (p₁.append (p₂.append p₃)),r₃⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
