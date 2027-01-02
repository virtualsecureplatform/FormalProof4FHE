module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasSearch

@[expose] public section
/-! Identify the two column slices compared after a previous source is found. -/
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
def aliasRow (cells : Addr) (n i : Nat) := (cells.slice n).element i

theorem alias_existing (methods : AliasMethods lib ops₁)
    (step : Transition lib 72 42 mem after)
    (prior : mem (.localSlot 40) = aliasOption (some k)) :
    SavedSlots aliasLive mem after ∧ after (.localSlot 54) = .bits k := by
  obtain ⟨_,ops,save⟩ := ImportAt.exit (keep := 54 :: aliasLive) (no_call_import rfl)
    methods.clean step rfl
  refine ⟨(ops.kept rfl).trans (save.thin (by decide)),?_⟩
  rw [save.slot_eq List.mem_cons_self]
  apply ops.extract (lo := 1) (len := 8) prior rfl
  intro _ h; rw [←overwrite h]; rfl

theorem AliasData.prior_view (data : AliasData sources maskPtr cells n roots grid mem)
    (methods : AliasMethods lib ops₁) (step : Transition lib 72 44 mem after)
    (lt : k < n) (pos : mem (.localSlot 54) = .bits k) :
    SavedSlots aliasLive mem after ∧
      after (.localSlot 51) = endView (aliasRow cells n k) (grid k) := by
  have wire : Wired 72 44 mem [.pointer (aliasRow cells n k) none] aliasLive := by
    rw [←overwrite data.columns,←overwrite pos]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,save,held,read₀⟩ := methods.one.apply_wired (d := 51) (fn := 73) step rfl wire (by decide)
  have row : (aliasRow cells n k).load _ = some (.vector (grid k)) := ((data.row k lt).saved save).read
  rw [derefVec,Loop.StdLib.sliceView,row] at read₀
  exact ⟨held,(Option.some.inj read₀).symm⟩

theorem alias_comparison (methods : AliasMethods lib ops₁)
    (step : Transition lib 72 46 mem after)
    (first : mem (.localSlot 51) = endView (aliasRow cells n k) (grid k))
    (pos : mem (.localSlot 15) = .bits j) :
    SavedSlots aliasKeep mem after ∧
      after (.localSlot 50) = endView (aliasRow cells n k) (grid k) ∧
      after (.localSlot 61) = .bits j := by
  obtain ⟨_,ops,save⟩ := ImportAt.exit (keep := 50 :: 61 :: aliasKeep) (no_call_import rfl)
    methods.clean step rfl
  have read₀ := ops.slice (lo := 0) (dst := 50) (a := 43487) (b := 1371) (c := 533) (e := 23517)
    first rfl rfl
  refine ⟨(ops.kept rfl).trans (save.thin (by decide)),
    (save.slot_eq (by decide)).trans read₀,?_⟩
  rw [save.slot_eq (by decide)]
  apply ops.extract (lo := 7) (len := 1) pos rfl
  intro _ h; rw [←overwrite h]; rfl

theorem AliasData.current_view (data : AliasData sources maskPtr cells n roots grid mem)
    (methods : AliasMethods lib ops₁) (step : Transition lib 72 48 mem after)
    (lt : j < n) (pos : mem (.localSlot 61) = .bits j) :
    SavedSlots (50 :: aliasKeep) mem after ∧
      after (.localSlot 58) = endView (aliasRow cells n j) (grid j) := by
  have wire : Wired 72 48 mem [.pointer (aliasRow cells n j) none] (50 :: aliasKeep) := by
    rw [←overwrite data.columns,←overwrite pos]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,save,held,read₀⟩ := methods.two.apply_wired (d := 58) (fn := 73) step rfl wire (by decide)
  have row : (aliasRow cells n j).load _ = some (.vector (grid j)) := ((data.row j lt).saved save).read
  rw [derefVec,Loop.StdLib.sliceView,row] at read₀
  exact ⟨held,(Option.some.inj read₀).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
