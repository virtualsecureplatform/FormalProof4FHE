module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasViews

@[expose] public section
/-! Read the borrowed oracle and commitment field used as the representative search key. -/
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

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
open HayateRustUllbcHeap (Address)
variable {sources maskPtr cells : Addr} {roots : Nat → Digest} {grid : Nat → List Datum}
    {retained : List Nat} {key₀ : Digest}
variable {ops₁ : AliasOps} {early : Nat} {idx₀ : Option Nat} {before₀ : Heap}
open Loop.StdLib (iterator)
open HayateRustUllbcHeap (read address operand)
open HayateRustUllbcMove (take)
theorem alias_commit (obj : mem (.localSlot 16) = .pointer ptr none)
    (found : ptr.load mem = some (poolItem pp cells)) :
    MachineCode.step mem (.assign (.slot 78 32064) (.use (.copy
      (.field (.deref (.slot 16 58045) 7049) (.adt 136 none) 1 58107)) false)) =
      some (replace mem (.localSlot 78) (.pointer cells none)) := by
  have field : HayateRustUllbcHeap.read mem (.field (.deref (.slot 16 58045) 7049) (.adt 136 none) 1 58107) =
      some (.pointer cells none) := by
    simp only [HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,Addr.load,obj,Datum.target,Datum.present,pure,
      Option.bind_eq_bind,Option.bind_some]
    rw [found]
    rfl
  simp only [MachineCode.step,MachineCode.evaluate,
    HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,field,Option.bind_eq_bind,
    Option.bind_some]
  rfl

theorem alias_digest (obj : mem (.localSlot 78) = .pointer ptr none)
    (found : ptr.load mem = some (rootWord key₀)) :
    MachineCode.step mem (.assign (.slot 46 393) (.use (.copy
      (.field (.deref (.slot 78 32064) 3182) (.adt 70 none) 0 393)) true)) =
      some (replace mem (.localSlot 46) (stampCell key₀)) := by
  have field : HayateRustUllbcHeap.read mem (.field (.deref (.slot 78 32064) 3182) (.adt 70 none) 0 393) =
      some (stampCell key₀) := by
    simp only [HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,Addr.load,obj,Datum.target,Datum.present,pure,
      Option.bind_eq_bind,Option.bind_some]
    rw [found]
    rfl
  simp only [MachineCode.step,MachineCode.evaluate,
    HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,field,Option.bind_eq_bind,
    Option.bind_some]
  rfl

theorem AliasData.digest (data : AliasData sources maskPtr cells n roots grid mem)
    (pos : mem (.localSlot 16) = .pointer (sources.element j) none)
    (lt : j < n) (steps : Locals 72 39 mem after) :
    after (.localSlot 46) = stampCell (roots j) := by
  obtain ⟨p,c,elem,root⟩ := data.oracle j lt
  obtain ⟨bb,hit,run⟩ := steps
  obtain ⟨m,early,tail⟩ := splitSteps (n := 3) run
  cases hit
  have saved := Loop.Wiring.Scratch.locals_kept (keep := [16]) early rfl
  have ref := alias_commit ((saved.slot_eq (by decide)).trans pos) (elem.saved saved).read
  have copy := alias_digest (root_eq m (.localSlot 78) (.pointer c none))
    (root.saved (saved.write (.pointer c none) (d := 78) (by decide))).read
  have final : after =
      replace (replace m (.localSlot 78) (.pointer c none)) (.localSlot 46) (stampCell (roots j)) := by
    apply Option.some.inj
    rw [←tail]
    exact (show localSteps [_,_] m = _ from by
      rw [localSteps,ref,Option.bind_eq_bind,Option.bind_some,localSteps,copy]; rfl)
  rw [final]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
