module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackRegistry

@[expose] public section
/-! Track the exact direct source, usage and answer slices across alias checks. -/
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
def aliasErrors : List Nat := [13,16,20,27,37,40,52,53]
def aliasCleanup : List Nat := [22,24,30,33,36]

theorem alias_errors (clean : lib.cleanup = Parents.discard) :
    Rejections lib 72 aliasErrors := by
  apply rejected_region (cleanup := aliasCleanup) (marks₀ := [20,40,53])
    clean (by decide) rfl (by decide +kernel) (by decide +kernel)
  intro j active m t trn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  apply explicit_error trn
  intro _ _ _
  rcases active with rfl | rfl | rfl
  · cases slot : m (.localSlot 73) <;> rw [←overwrite slot] <;> rfl
  · cases slot : m (.localSlot 35) <;> rw [←overwrite slot] <;> rfl
  · cases slot : m (.localSlot 64) <;> rw [←overwrite slot] <;> rfl

def aliasKeep := [1,2,3,4,10]
def aliasLive := 15 :: 16 :: aliasKeep

def poolItem (p c : Addr) := Datum.data 136 none [.pointer p none,.pointer c none]

/-- The three borrowed slices at the direct coalescing loop. Each slot is used,
    and every root read is relative to the corresponding parameter entry. -/
structure AliasData (sources maskPtr cells : Addr) (n : Nat) (roots : Nat → Digest)
    (grid : Nat → List Datum) (m : Heap) : Prop where
  src : m (.localSlot 1) = .pointer sources (some n)
  mask : ∃ width, m (.localSlot 2) = .pointer maskPtr (some width) ∧
    ∀ j < n, j < width ∧ OuterRead ((maskPtr.slice width).element j) (.bits 1) m
  columns : m (.localSlot 3) = .pointer cells (some n)
  oracle : ∀ j < n, ∃ p c, OuterRead (sources.element j) (poolItem p c) m ∧
    OuterRead c (rootWord (roots j)) m
  row : ∀ j < n, OuterRead ((cells.slice n).element j) (.vector (grid j)) m

theorem AliasData.kept (data : AliasData sources maskPtr cells n roots grid mem)
    (save : SavedSlots keep mem after) (sub : [1,2,3].all keep.contains = true) :
    AliasData sources maskPtr cells n roots grid after := by
  have live : ∀ i ∈ [1,2,3], i ∈ keep :=
    fun i h => List.contains_iff_mem.mp (List.all_eq_true.mp sub i h)
  obtain ⟨w,ptr,active⟩ := data.mask
  refine ⟨(save.slot_eq (live _ (by decide))).trans data.src,
    ⟨w,(save.slot_eq (live _ (by decide))).trans ptr,
      fun j lt => ⟨(active j lt).1,(active j lt).2.saved save⟩⟩,
    (save.slot_eq (live _ (by decide))).trans data.columns,?_,
    fun j lt => (data.row j lt).saved save⟩
  intro j lt
  obtain ⟨p,c,elem,read⟩ := data.oracle j lt
  exact ⟨p,c,elem.saved save,read.saved save⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
