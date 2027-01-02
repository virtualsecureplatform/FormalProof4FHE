module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafMove

@[expose] public section
/-! Preserve the actual lookup proof, forms, tickets, point and claims through Rust source validation. -/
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
set_option maxRecDepth 135000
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

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

def LeafGuard (lib : Imports S) (ver : Entry) :=
  ∀ j ∈ leafCheckSites, ImportAt lib (algebraFor ver) j false leafKeep

set_option maxHeartbeats 90000000 in
theorem leaf_region (ver : Entry) :
    exitsTo (algebraFor ver) 162 leafCheckSites leafErrors = true ∧
    leafCheckSites.all (plainBlock leafKeep (algebraFor ver)) = true := by
  cases ver <;> decide +kernel

theorem accepted_leaf_loop
    (run : AcceptsFrom lib (algebraFor ver) post 136 mem)
    (clean : lib.cleanup = Parents.discard)
    (safe : LeafGuard lib ver) :
    ∃ m, SavedSlots leafKeep mem m ∧ AcceptsFrom lib (algebraFor ver) post 162 m := by
  apply (leaf_errors ver clean).interval run (by decide) (leaf_region ver).1
  intro j active _ _ trn
  exact unchanged_import trn clean (safe j active) (List.all_eq_true.mp (leaf_region ver).2 j active)

structure LeafInput (g : AlgebraArgs) (forms coins trials pt cur : List Datum) (m : Heap) : Prop where
  ready : AlgebraReady g m
  table : FullRequests 5 forms m
  width : m (.localSlot 75) = .bits 8
  tickets : m (.localSlot 128) = .vector coins
  rhos : m (.localSlot 208) = .vector trials
  point : m (.localSlot 209) = .vector pt
  claims : m (.localSlot 210) = .vector cur

theorem LeafInput.kept (input : LeafInput g rows coins trials pt cur mem)
    (save : SavedSlots leafKeep mem after) :
    LeafInput g rows coins trials pt cur after :=
  ⟨input.ready.kept (save.thin (by decide)), input.table.kept (save.thin (by decide)),
   (save.slot_eq (by decide)).trans input.width, (save.slot_eq (by decide)).trans input.tickets,
   (save.slot_eq (by decide)).trans input.rhos, (save.slot_eq (by decide)).trans input.point,
   (save.slot_eq (by decide)).trans input.claims⟩

theorem leaf_input
    (run : Execution (handler lib fuel depth) lib.cleanup (algebraFor ver) post y
      (some 0) origin x ps)
    (ok : passed (algebraFor ver) post) (seen : Occurs ps 114 p)
    (clean : lib.cleanup = Parents.discard) (safe : LeafGuard lib ver)
    (ready : AlgebraReady g p.after)
    (table : FullRequests 5 rows p.after)
    (width : p.after (.localSlot 75) = .bits 8)
    (tickets : p.after (.localSlot 128) = .vector coins)
    (answer : p.after (.localSlot 155) = layersResult trials pt cur) :
    ∃ m, SavedSlots (128::algebraKeep) p.after m ∧
      LeafInput g rows coins trials pt cur m ∧ AcceptsFrom lib (algebraFor ver) post 162 m := by
  have start := Occurs.resume_at (k := 117) run ok seen (algebra_bound ver)
    (by cases ver <;> decide +kernel)
  obtain ⟨m,steps,next⟩ := (leaf_errors ver clean).walk
    (pcs := [117,121,124,127,131]) (dst := 136) start (by cases ver <;> decide +kernel)
  obtain ⟨saved,a,b,c⟩ := leaf_walk steps answer
  have init : LeafInput g rows coins trials pt cur m :=
    ⟨ready.kept (saved.thin (by decide)),table.kept (saved.thin (by decide)),
      (saved.slot_eq (by decide)).trans width,(saved.slot_eq (by decide)).trans tickets,a,b,c⟩
  obtain ⟨_,held,tail⟩ := accepted_leaf_loop next clean safe
  exact ⟨_,saved.trans (held.thin (by decide)),init.kept held,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
