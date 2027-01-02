module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSlotCount

@[expose] public section
/-! Preserve equality of the source count through mapping, borrowing and slice transport. -/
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

open Loop.StdLib (range)
variable {count₀ : Nat}

variable {off v₀ : Nat}

theorem SizeMap.exact_size (ok : SizeMap lib i j)
    (tr : Transition lib i j mem after) (initial : SliceSize src count₀ mem)
    (pc : Loop.producer i j = some (dst,fn))
    (arg : carries i j 1 d = true)
    (safe : apart i j 0 1 src d = true)
    (copy : (source i j).map (fun b => b.body.take 1) = some [reborrow src d u v₀ h t]) :
    VectorSize dst count₀ after := by
  obtain ⟨a,cell⟩ := initial
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,hit,_,sent,_,result⟩ := Loop.produced pc valid here
  obtain ⟨m,prepared⟩ := prepared_at valid here hit
  have slice := prepared.ops.slice cell safe copy
  have read := (prepared.moved 1 d arg).trans (congrArg some slice)
  have checked := ok _ _ _ _ _ sent
  unfold mapsSources at checked
  rw [read] at checked
  cases eq : ev.answer.value <;> rw [eq] at checked <;> try contradiction
  exact ⟨_,result.trans eq,beq_iff_eq.mp checked⟩

theorem VectorSize.view (small : VectorSize src count₀ mem)
    (tr : Transition lib i j mem after) (reader : ReadOnlyAt lib i j derefVec)
    (pc : Loop.producer i j = some (dst,fn))
    (arg : carries i j 0 d = true) (kept : keeps [src] i j = true) (diff : dst ≠ src)
    (safe : apart i j off 2 src d = true)
    (ref : ∀ m : Heap, Parents.readPart i j off 2 d m = some (Parents.localPointer src)) :
    SliceSize dst count₀ after := by
  obtain ⟨rows,stored,le⟩ := small
  obtain ⟨mid,ev,step⟩ := pure_step tr reader pc
  obtain ⟨rs,held,ptr⟩ := step.columns (step.ops.extract stored safe (fun m _ => ref m))
    arg kept diff
  rw [stored] at held
  cases held
  exact ⟨_,by rw [←le];exact ptr⟩

theorem SliceSize.cross (small : SliceSize src count₀ mem)
    (sent : Sends i j k mem after)
    (saved : keeps [] i j = true) (arg : carries i j n d = true)
    (safe : apart i j off 1 src d = true)
    (copy : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [reborrow src d u v₀ h t]) :
    SliceSize (n+1) count₀ after := by
  obtain ⟨a,ptr⟩ := small
  obtain ⟨_,_,_,ops,_,_,args⟩ := sent.unpack saved
  exact ⟨migrate push a,(args _ _ arg).trans (congrArg (value push)
    (ops.slice ptr safe copy))⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
