module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDigitStable

@[expose] public section
/-! Preserve the nested oracle references across preflight and lookup verification. -/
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

open HayateRustUllbcMirror (Mirror)
variable {flags : List Datum} {selector : PureFn}
    {mark : Nat → List Datum → List Datum → Option (List Datum)}
/-- The source vector may live in another frame. The commitment pointers
    within that vector all address the allocation of the submitted proof. -/
def AliasRegistry (addr : Addr) (ℓ n : Nat) (roots : Nat → Digest) (m : Heap) :=
  ∀ j < n, ∃ p c, (addr.element j).load m = some (poolItem p c) ∧
    base c = some (.allocation ℓ) ∧ c.load m = some (rootWord (roots j))

theorem AliasRegistry.held (data : AliasRegistry sources ℓ n roots mem)
    (loc : base sources = some (.allocation root))
    (save₁ : RowKept keep root mem after) (save₂ : RowKept more ℓ mem after) :
    AliasRegistry sources ℓ n roots after := by
  intro j lt
  obtain ⟨p,c,cell,atRoot,found⟩ := data j lt
  exact ⟨p,c,(same_root_read (ptr := sources.element j) loc save₁.cell).trans cell,
    atRoot,(same_root_read atRoot save₂.cell).trans found⟩

theorem AliasRegistry.entered (data : AliasRegistry sources ℓ n roots mem)
    (copy : Mirror mem after) :
    AliasRegistry (migrate push sources) (2*ℓ+1) n roots after := by
  intro j lt
  obtain ⟨p,c,cell,atRoot,found⟩ := data j lt
  refine ⟨migrate push p,migrate push c,?_,pushed_allocation atRoot,?_⟩
  · change (migrate push (sources.element j)).load after = _
    rw [copy.load,cell]
    rfl
  rw [copy.load,found,Option.map_some,root_fixed]

structure AliasPool (tx ℓ n : Nat) (roots : Nat → Digest) (mem : Heap) : Prop where
  stored : ∃ sources root, mem (.localSlot 3) = .pointer sources (some n) ∧
    base sources = some (.allocation root) ∧ tx ≠ root ∧ AliasRegistry sources ℓ n roots mem

theorem AliasPool.kept (pool : AliasPool tx ℓ n roots mem)
    (save : SavedSlots keep mem after) (live : 3 ∈ keep) :
    AliasPool tx ℓ n roots after := by
  obtain ⟨p,r,ptr₀,loc,free,data⟩ := pool.stored
  exact ⟨p,r,(save.slot_eq live).trans ptr₀,loc,free,data.held loc (row_kept save) (row_kept save)⟩

theorem AliasPool.through_lookup (pool : AliasPool tx ℓ n roots origin)
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (prior : Before lib 23 90 origin mem) (saved : SavedSlots algebraKeep mem after) :
    AliasPool tx ℓ n roots after := by
  obtain ⟨⟨p,r,ref,loc,free,data⟩⟩ := pool
  obtain ⟨_,early,path⟩ := prior.segment (pcs := [86,88]) (srcPC := 86)
    (algebra_edges .direct16).1 (algebra_bound .direct16) (by decide)
  have base₀ : atRow 3 r origin := by rw [atRow,ref]; exact loc
  have begin₀ := st.shared (ver := .direct16) safe extra (by decide) (by decide) base₀ free early (.inr rfl)
  have proof₀ := st.prefix (ver := .direct16) safe early (.inr rfl)
  have live := st.held proof₀ (by decide)
  have held := live.fork_shared (ver := .direct16) safe path free
  have proof := live.fork (ver := .direct16) safe path
  exact AliasPool.kept ⟨p,r,(held.slot_eq (by decide)).trans
    ((begin₀.slot_eq (by decide)).trans ref),loc,free,
    (data.held loc begin₀ proof₀).held loc held proof⟩ saved (by decide)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
