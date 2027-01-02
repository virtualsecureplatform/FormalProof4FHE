module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasMethods

@[expose] public section
/-! Initialize the direct enumeration with the source slice and an empty list. -/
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
def aliasVector (retained : List Nat) := Datum.vector (retained.map Datum.bits)

structure AliasCursor (sourcePtr used values : Addr) (n : Nat) (roots : Nat → Digest)
    (grid : Nat → List Datum) (retained : List Nat) (j : Nat) (mem : Heap) : Prop
    extends AliasData sourcePtr used values n roots grid mem where
  acc : mem (.localSlot 4) = aliasVector retained
  pos : mem (.localSlot 10) = iterator sourcePtr n j

theorem AliasCursor.kept (cursor : AliasCursor sources maskPtr cells n roots grid retained j mem)
    (save : SavedSlots keep mem after) (sub : aliasKeep.all keep.contains = true) :
    AliasCursor sources maskPtr cells n roots grid retained j after := by
  have held : SavedSlots aliasKeep mem after :=
    save.thin (fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp sub _ h))
  exact ⟨cursor.toAliasData.kept held (by decide),(held.slot_eq (by decide)).trans cursor.acc,
    (held.slot_eq (by decide)).trans cursor.pos⟩

theorem AliasData.started (st : AliasData sources maskPtr cells n roots grid mem)
    (methods : AliasMethods lib ops₁) (walk : Walk lib 72 [0,2,4,7,8] mem after) :
    AliasCursor sources maskPtr cells n roots grid [] 0 after := by
  obtain ⟨m₀,a,path⟩ := walk.uncons
  obtain ⟨m₂,b,path⟩ := path.uncons
  obtain ⟨m₄,c,path⟩ := path.uncons
  obtain ⟨m₇,d,e⟩ := path.uncons
  have w₀ : Wired 72 0 mem [] [1,2,3] := ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,h₀,empty⟩ := methods.empty.apply_wired (d := 4) (fn := 1067) a rfl w₀ (by decide)
  have src := (h₀.slot_eq (by decide : 1 ∈ [1,2,3])).trans st.src
  obtain ⟨m,ev,step⟩ := pure_step (d := 8) (fn := 746) b methods.iter rfl
  have h₂ := step.kept (keep := [1,2,3,4]) rfl (by decide)
  have arg : m (.localSlot 9) = .pointer sources (some n) :=
    step.ops.slice (lo := 6) (a := 28959) (b := 7566) (c := 533) (e := 20969) src rfl rfl
  have sent := (step.moved 0 9 rfl).trans (congrArg some arg)
  have first : m₂ (.localSlot 8) = iterator sources n 0 := by
    rw [step.stored]
    have reply := step.answer
    cases eq : ev.request.values with
    | nil => rw [eq] at sent; contradiction
    | cons x xs =>
      rw [eq] at sent reply
      cases Option.some.inj sent
      cases xs <;> first | contradiction | exact (Option.some.inj reply).symm
  have w₄ : Wired 72 4 m₂ [iterator sources n 0] [1,2,3,4] := by
    rw [←overwrite first]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,h₄,enum⟩ := methods.enum.apply_wired (d := 7) (fn := 1999) c rfl w₄ (by decide)
  have second : m₄ (.localSlot 7) = iterator sources n 0 := (Option.some.inj enum).symm
  have w₇ : Wired 72 7 m₄ [iterator sources n 0] [1,2,3,4] := by
    rw [←overwrite second]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,h₇,into⟩ := methods.into.apply_wired (d := 6) (fn := 2000) d rfl w₇ (by decide)
  have third : m₇ (.localSlot 6) = iterator sources n 0 := (Option.some.inj into).symm
  have data := st.kept h₀ (by decide)
  have hold := (h₂.trans h₄).trans h₇
  have same : m₇ (.localSlot 4) = aliasVector [] :=
    (hold.slot_eq (by decide)).trans (Option.some.inj empty).symm
  have last : SavedSlots [1,2,3,4] m₇ after ∧ after (.localSlot 10) = iterator sources n 0 := by
    apply fixed_step (test := fun m => SavedSlots [1,2,3,4] m₇ m ∧
      m (.localSlot 10) = iterator sources n 0) e.single
    intro _ _ _
    rw [←overwrite third]
    exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  exact ⟨(data.kept hold (by decide)).kept last.1 (by decide),
    (last.1.slot_eq (by decide)).trans same,last.2⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
