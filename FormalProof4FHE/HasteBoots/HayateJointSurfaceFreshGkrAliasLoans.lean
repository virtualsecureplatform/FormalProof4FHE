module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasInput

@[expose] public section
/-! Recover both vector dereferences and the oracle slice used by the direct verifier. -/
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
def usedBuffer := factorRoot 88

structure AliasLoans (g : AlgebraArgs) (ℓ n : Nat) (roots : Nat → Digest)
    (src : Addr) (flags : List Datum) (m : Heap) : Prop where
  pool : m (.localSlot 333) = .pointer src (some n)
  mask : m (.localSlot 334) = endView usedBuffer flags
  rows : m (.localSlot 339) = endView (lookupField g.proof 3) g.sources
  stored : m (.localSlot 88) = .vector flags
  used : ∀ j < n, flags[j]? = some (.bits 1)
  data : AliasRegistry src ℓ n roots m
  located : OnAllocation src

theorem AliasInput.borrowed (input : AliasInput g tx ℓ n roots grid mem)
    (methods : SelectMethods lib 23 chooseClaims)
    (path : Walk lib 23 [225,227] mem after) :
    AliasInput g tx ℓ n roots grid after ∧
      ∃ src flags, AliasLoans g ℓ n roots src flags after := by
  obtain ⟨src,r,ref,loc,_,data⟩ := input.pool.stored
  obtain ⟨flags,stored,active⟩ := input.marked
  obtain ⟨m₀,a,b⟩ := path.uncons
  obtain ⟨u,e,call⟩ := pure_step (d := 335) (fn := 1380) a methods.used rfl
  have source : u (.localSlot 333) = .pointer src (some n) :=
    call.ops.slice (lo := 8) (a := 19372) (b := 7566) (c := 533) (e := 47198) ref rfl rfl
  have ptr : u (.localSlot 336) = localPointer 88 :=
    call.ops.set (idx := 13) (len := 2) rfl (fun _ => rfl)
  have arg := (call.moved 0 336 rfl).trans (congrArg some ptr)
  have saved := call.saved selectionKeep rfl
  have s₁ := call.kept (keep := selectionKeep) rfl (by decide)
  have mask : m₀ (.localSlot 335) = endView usedBuffer flags :=
    call.view_at arg (factor_load ((saved.slot_eq (by decide)).trans stored))
  have exposed := ((call.after_locals (keep := [333]) rfl (by decide)).slot_eq
    List.mem_cons_self).trans source
  obtain ⟨v,f,rows⟩ := pure_step (d := 339) (fn := 178) b.single methods.cells rfl
  have view : v (.localSlot 334) = endView usedBuffer flags :=
    rows.ops.slice (lo := 0) (a := 47205) (b := 47202) (c := 533) (e := 47204) mask rfl rfl
  have read : v (.localSlot 340) = .pointer (lookupField g.proof 3) none := by
    apply rows.ops.extract (lo := 6) (len := 2) ((s₁.slot_eq (by decide)).trans input.ptr) rfl
    intro _ live
    rw [←overwrite live]
    rfl
  have atPtr := (rows.moved 0 340 rfl).trans (congrArg some read)
  have s₂ := rows.kept (keep := 333 :: selectionKeep) rfl (by decide)
  have held := s₁.trans (s₂.thin (by decide))
  exact ⟨input.kept held (by decide),src,flags,(s₂.slot_eq List.mem_cons_self).trans exposed,
    ((rows.after_locals (keep := [334]) rfl (by decide)).slot_eq List.mem_cons_self).trans view,
    rows.outer_view atPtr (input.rows.saved s₁) rfl,
    (held.slot_eq (by decide)).trans stored,active,
    data.held loc (row_kept held) (row_kept held),r,loc⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
