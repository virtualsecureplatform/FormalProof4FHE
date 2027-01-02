module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasOps

@[expose] public section
/-! Fix the iterator, vector and source comparison interfaces of unique_used_sources. -/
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
def nextAlias (src : Addr) (n i : Nat) : Reply :=
  if i < n then
    ⟨.data 967 (some 1) [.tuple [.bits i,.pointer (.element src i) none]],
      [.update (.arg 0) (iterator src n (i+1))]⟩
  else ⟨.data 967 (some 0) [],[]⟩

def advanceAlias (mem : Heap) : List Datum → Option Reply
  | [.pointer addr none] => do
    let .tuple [.pointer a (some n),.bits i] ← addr.load mem | none
    return nextAlias a n i
  | _ => none

theorem advance_alias_safe (call : advanceAlias mem xs = some ans) :
    Cells.Admissible mem xs ans.changes := by
  unfold advanceAlias at call
  split at call <;> try contradiction
  obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp call
  split at call <;> try contradiction
  cases call
  unfold nextAlias
  split
  · exact Cells.one rfl
  exact Cells.empty

def aliasContext := [18,21,23,25,26,28,31,32,34,38]

structure AliasMethods (lib : Imports S) (ops : AliasOps) : Prop where
  clean : lib.cleanup = Parents.discard
  empty : ReadOnlyAt lib 72 0 emptySources
  iter : ReadOnlyAt lib 72 2 iterSlice
  enum : ReadOnlyAt lib 72 4 enumerateSlice
  into : ReadOnlyAt lib 72 7 intoSelf
  next : ∀ x m q ans y, lib.foreign 72 9 x m q = some (ans,y) →
    advanceAlias m q.values = some ans
  finish : ImportAt lib 72 11 false [4]
  context : ∀ j ∈ aliasContext, ImportAt lib 72 j false aliasLive
  held : ReadOnlyAt lib 72 35 derefVec
  select : ReadOnlyAt lib 72 39 (aliasSelect ops)
  append : ∀ x m q ans y, lib.foreign 72 43 x m q = some (ans,y) →
    pushSources m q.values = some ans
  one : ReadOnlyAt lib 72 44 derefVec
  two : ReadOnlyAt lib 72 48 derefVec
  same : ReadOnlyAt lib 72 49 (aliasCompare ops)

theorem AliasData.keys (data : AliasData sources maskPtr cells n roots grid mem) :
    (List.range n).mapM (aliasRoot mem sources) =
      some ((List.range n).map fun j => stampCell (roots j)) := by
  suffices ∀ ks : List Nat, (∀ j ∈ ks, j < n) →
      ks.mapM (aliasRoot mem sources) = some (ks.map fun j => stampCell (roots j)) from
    this _ (fun _ h => List.mem_range.mp h)
  intro ks
  induction ks with
  | nil => intro; rfl
  | cons i rest ih =>
    intro lt
    obtain ⟨p,c,elem,read⟩ := data.oracle i (lt _ List.mem_cons_self)
    have root : aliasRoot mem sources i = some (stampCell (roots i)) := by
      rw [aliasRoot,elem.read]
      simp only [poolItem,Option.bind_eq_bind,Option.bind_some,read.read,root_stamp]
      rfl
    rw [List.mapM_cons,root,Option.bind_eq_bind,Option.bind_some,
      ih (fun _ h => lt _ (List.mem_cons_of_mem _ h))]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
