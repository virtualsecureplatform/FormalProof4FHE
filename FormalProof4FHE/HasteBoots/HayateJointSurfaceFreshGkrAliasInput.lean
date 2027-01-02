module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasPool

@[expose] public section
/-! Preserve the source, mask and reduced answer inputs through transcript closure. -/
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
theorem AliasPool.closed (pool : AliasPool tx ℓ n roots mem)
    (input : SelectionInput g ℓ tx trials pt pulled mem)
    (clean : lib.cleanup = Parents.discard) (guard₀ : SelectionGuard lib .direct16)
    (path : Walk lib 23 [221,223] mem after) : AliasPool tx ℓ n roots after := by
  obtain ⟨p,r,ref,loc,free,data⟩ := pool.stored
  have saved := (input.closed clean guard₀ path).1
  have active : atRow 3 r mem := by rw [atRow,ref]; exact loc
  obtain ⟨_,a,b⟩ := path.uncons
  have start := unchanged_import a clean (guard₀ 221 (by decide)) rfl
  have live := input.held (row_kept start)
  have held := row_transition b.single (slot := 3) (keep := selectionKeep) (ℓ := r)
    (by decide) ((row_kept start).address (by decide) active) (guard₀ 223 (by decide)).row
    clean (live.pair_protected .direct16 free) rfl
  exact ⟨p,r,(saved.slot_eq (by decide)).trans ref,loc,free,
    data.held loc ((row_kept start).trans held) saved⟩

def MarkedAt (n : Nat) (mem : Heap) := ∃ flags : List Datum,
  mem (.localSlot 88) = .vector flags ∧ ∀ i < n, flags[i]? = some (.bits 1)

theorem MarkedAt.preserved (marks : MarkedAt n mem)
    (held : after (.localSlot 88) = mem (.localSlot 88)) : MarkedAt n after := by
  obtain ⟨flags,eq,all⟩ := marks
  exact ⟨flags,held.trans eq,all⟩

structure AliasInput (g : AlgebraArgs) (tx ℓ n : Nat) (roots : Nat → Digest)
    (grid : Nat → List Datum) (mem : Heap) : Prop where
  pool : AliasPool tx ℓ n roots mem
  marked : MarkedAt n mem
  ptr : mem (.localSlot 6) = .pointer g.proof none
  rows : OuterRead (lookupField g.proof 3) (.vector g.sources) mem
  width : g.sources.length = n
  table : ∀ i < n, g.sources[i]? = some (.vector (grid i)) ∧
    value push (.vector (grid i)) = .vector (grid i)

theorem AliasInput.kept (input : AliasInput g tx ℓ n roots grid mem)
    (hold : SavedSlots keep mem after) (sub : [3,6,88].all keep.contains = true) :
    AliasInput g tx ℓ n roots grid after := by
  have live : ∀ d ∈ [3,6,88], d ∈ keep :=
    fun d h => List.contains_iff_mem.mp (List.all_eq_true.mp sub d h)
  exact ⟨input.pool.kept hold (live 3 (by decide)),input.marked.preserved
    (hold.slot_eq (live 88 (by decide))),
    (hold.slot_eq (live 6 (by decide))).trans input.ptr,input.rows.saved hold,input.width,input.table⟩

theorem AliasInput.close (input : AliasInput g tx ℓ n roots grid mem)
    (read₀ : SelectionInput g ℓ tx trials pt pulled mem)
    (clean : lib.cleanup = Parents.discard) (guard₀ : SelectionGuard lib .direct16)
    (path : Walk lib 23 [221,223] mem after) :
    AliasInput g tx ℓ n roots grid after := by
  obtain ⟨held,read⟩ := read₀.closed clean guard₀ path
  exact ⟨input.pool.closed read₀ clean guard₀ path,input.marked.preserved (held.slot_eq (by decide)),
    read.proof,read.sources,input.width,input.table⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
