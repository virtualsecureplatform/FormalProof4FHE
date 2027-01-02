module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrGeometryErrors

@[expose] public section
/-! Propagate the public extension degree through Rust calls without assuming foreign callbacks preserve all memory. -/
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

def SixthDegree (mem : Heap) :=
  ∀ n, tagOrBits (mem (.global 5)) = some n → n = 6

theorem SixthDegree.reached
    (bound : Cells.Boundary lib) (reach : Reach lib pick entry i x mem xs ans y a)
    (degree : entry.heap (.global 5) = .bits 6) :
    SixthDegree (enter i mem xs) := by
  intro n seen
  have raw := reached_global bound reach seen
  rw [degree] at raw
  exact (Option.some.inj raw).symm

theorem SixthDegree.saved (degree : SixthDegree mem)
    (saved : SavedSlots keep mem after) : SixthDegree after := by
  intro n seen
  rw [saved.globals] at seen
  exact degree n seen

theorem SixthDegree.preserves (degree : SixthDegree mem)
    (saved : Cells.Preserves mem after) : SixthDegree after :=
  fun n seen => degree n (saved (.global 5) rfl n seen)

theorem SixthDegree.entered (degree : SixthDegree mem) (k : Nat) (xs : List Datum) :
    SixthDegree (enter k mem xs) := by
  intro n seen
  rw [global_enter] at seen
  exact degree n seen

theorem SixthDegree.before (degree : SixthDegree origin) (bound : Cells.Boundary lib)
    (top : i < count) (prior : Before lib i j origin mem) : SixthDegree mem := by
  obtain ⟨_,_,_,_,_,_,_,run,init,p,tail,eq,_,_,rfl⟩ := prior
  exact degree.preserves (prefix_preserves bound top run (p := p)
    (by rw [eq]; simp))

theorem SixthDegree.step (degree : SixthDegree mem) (bound : Cells.Boundary lib)
    (top : i < count) (trn : Transition lib i j mem after) : SixthDegree after := by
  obtain ⟨p,g,d,valid,rfl,rfl,rfl⟩ := trn
  exact degree.preserves (Cells.body (Cells.dispatched bound.foreign (bound.children g d))
    bound.cleanup top valid.hit valid.executed)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
