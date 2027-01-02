module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlias

@[expose] public section
/-! Specify the two foreign alias helpers and the prefix covered by the retained indices. -/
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
/-- The two read-only helpers in the loop. A returned index must be
    in the accumulator and point to the very digest being searched for. -/
structure AliasOps where
  find : List Datum → List Datum → Datum → Option (Option Nat)
  same : List Datum → List Datum → Option Bool

def AliasOps.Sound (ops : AliasOps) :=
  ∀ (roots : Nat → Digest) (n : Nat) (held : List Nat) (goal : Digest) (k : Nat),
    ops.find ((List.range n).map fun j => stampCell (roots j))
      (held.map Datum.bits) (stampCell goal) = some (some k) →
      k ∈ held ∧ k < n ∧ roots k = goal

def AliasOps.Cover (ops : AliasOps) (roots : Nat → Digest) (grid : Nat → List Datum)
    (held : List Nat) (limit : Nat) :=
  ∀ i < limit, ∃ k ∈ held, roots k = roots i ∧ (k = i ∨ ops.same (grid k) (grid i) = some true)

theorem AliasOps.Cover.add {ops₀ : AliasOps}
    (old : ops₀.Cover roots grid retained j) :
    ops₀.Cover roots grid (retained ++ [j]) (j+1) := by
  intro i lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | rfl
  · obtain ⟨k,mem,seen⟩ := old i prev
    exact ⟨k,List.mem_append_left _ mem,seen⟩
  exact ⟨i,by simp,rfl,.inl rfl⟩

theorem AliasOps.Cover.repeatAt {ops₀ : AliasOps}
    (old : ops₀.Cover roots grid retained j) (used : k ∈ retained)
    (id₀ : roots k = roots j) (checked : ops₀.same (grid k) (grid j) = some true) :
    ops₀.Cover roots grid retained (j+1) := by
  intro i lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | rfl
  · exact old i prev
  exact ⟨k,used,id₀,.inr checked⟩

def aliasRoot (m : Heap) (src : Addr) (j : Nat) := do
  let .data 136 none [_,.pointer c none] ← (src.element j).load m | none
  let .data 70 none [digest] ← c.load m | none
  return digest

def aliasOption : Option Nat → Datum
  | none => .data 169 (some 0) []
  | some j => .data 169 (some 1) [.bits j]

def aliasSelect (ops : AliasOps) : PureFn := fun m xs => do
  let [.pointer src (some n),held,goal] := xs | none
  let keys ← (List.range n).mapM (aliasRoot m src)
  let reps ← borrowSlice m held
  return aliasOption (← ops.find keys reps goal)

def aliasCompare (ops : AliasOps) : PureFn := fun m xs => do
  let [l,r] := xs | none
  let a ← borrowSlice m l
  let b ← borrowSlice m r
  return .bits (← ops.same a b).toNat

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
