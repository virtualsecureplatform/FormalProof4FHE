module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasDigest

@[expose] public section
/-! Bind representative lookup to the current digest and the actual accumulator. -/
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
def AliasChoice (roots : Nat → Digest) (n : Nat) (held : List Nat) (j : Nat) :
    Option Nat → Prop
  | none => True
  | some k => k ∈ held ∧ k < n ∧ roots k = roots j

theorem AliasCursor.search (st : AliasCursor sources maskPtr cells n roots grid retained i mem)
    (sound : ops₁.Sound) (pos : mem (.localSlot 16) = .pointer (sources.element j) none)
    (lt : j < n) (methods : AliasMethods lib ops₁) (trn : Transition lib 72 39 mem after)
    (src : mem (.localSlot 41) = .pointer sources (some n))
    (reps₀ : mem (.localSlot 43) = endView heldAddress (retained.map Datum.bits)) :
    SavedSlots aliasLive mem after ∧ ∃ out,
      after (.localSlot 40) = aliasOption out ∧ AliasChoice roots n retained j out := by
  obtain ⟨m,e,call⟩ := pure_step (d := 40) (fn := 2003) trn methods.select rfl
  have lo : m (.localSlot 41) = .pointer sources (some n) :=
    ((call.ops.kept (keep := [41]) rfl).slot_eq List.mem_cons_self).trans src
  have mid : m (.localSlot 42) = endView heldAddress (retained.map Datum.bits) :=
    call.ops.slice (lo := 0) (a := 57954) (b := 30552) (c := 533) (e := 42964) reps₀ rfl rfl
  have hi := st.toAliasData.digest pos lt call.ops
  have a := (call.moved 0 41 rfl).trans (congrArg some lo)
  have b := (call.moved 1 42 rfl).trans (congrArg some mid)
  have c := (call.moved 2 46 rfl).trans (congrArg some hi)
  have saved := st.kept (call.saved aliasLive rfl) (by decide)
  have raw : borrowSlice e.taken (endView heldAddress (retained.map Datum.bits)) =
      some (retained.map Datum.bits) := local_slice (d := 4) saved.acc
  have result := call.answer
  refine ⟨call.kept rfl (by decide),?_⟩
  unfold aliasSelect at result
  split at result <;> try contradiction
  next addr len held goal eq =>
    rw [eq] at a b c
    have pos₀ : Datum.pointer addr (some len) = .pointer sources (some n) := Option.some.inj a
    have view : held = _ := Option.some.inj b
    have key : goal = _ := Option.some.inj c
    cases pos₀
    rw [view,key] at result
    rw [saved.toAliasData.keys,Option.bind_eq_bind,Option.bind_some,raw] at result
    simp only [Option.bind_eq_bind,Option.bind_some] at result
    obtain ⟨out,seen,reply⟩ := Option.bind_eq_some_iff.mp result
    refine ⟨out,call.stored.trans (Option.some.inj reply).symm,?_⟩
    cases out
    · trivial
    exact sound _ _ _ _ _ seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
