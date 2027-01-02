module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasCursor

@[expose] public section
/-! Follow the iterator and push writebacks to the exact local slots. -/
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
theorem alias_update {call : Heap → List Datum → Option Reply}
    (step : Transition lib 72 j mem after)
    (supplied : ∀ x m q ans y, lib.foreign 72 j x m q = some (ans,y) →
      call m q.values = some ans)
    (site : producer 72 j = some (d,fn)) (wire : Wired 72 j mem xs keep) :
    ∃ m out ans, SavedSlots keep mem m ∧ call m xs = some ans ∧
      effects m xs ans.changes = some out ∧ after = replace out (.localSlot d) ans.value := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨r,event,_,sent,placed,_⟩ := Loop.produced site valid here
  obtain ⟨args,kept⟩ := wire.live valid here event
  have called := valid.called
  rw [event] at called
  obtain ⟨_,run⟩ := called.visible
  have update := run.changed
  have ret := supplied _ _ _ _ _ sent
  rw [args] at ret update
  exact ⟨_,_,_,kept,ret,update,placed⟩

def aliasItem (a : Addr) (j : Nat) :=
  Datum.data 967 (some 1) [.tuple [.bits j,.pointer (.element a j) none]]

theorem AliasCursor.advance (cursor : AliasCursor sources maskPtr cells n roots grid retained j mem)
    (methods : AliasMethods lib ops₁) (step : Transition lib 72 9 mem after) :
    if j < n then
      AliasCursor sources maskPtr cells n roots grid retained (j+1) after ∧
        after (.localSlot 11) = aliasItem sources j
    else after (.localSlot 4) = aliasVector retained ∧
      after (.localSlot 11) = .data 967 (some 0) [] := by
  have wire : Wired 72 9 mem [localPointer 10] aliasKeep :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨m,out,ans,kept,ret,changes,post⟩ := alias_update (fn := 2001) (d := 11)
    step methods.next rfl wire
  have st := cursor.kept kept (by decide)
  rw [localPointer,advanceAlias,Addr.load,st.pos] at ret
  have eq : nextAlias sources n j = ans := Option.some.inj ret
  subst ans
  rw [post]
  unfold nextAlias at changes ⊢
  by_cases lt : j < n
  · rw [ite_eq_left lt] at changes
    simp only [ite_eq_left lt]
    have written : replace m (.localSlot 10) (iterator sources n (j+1)) = out :=
      Option.some.inj changes
    rw [←written]
    have save : SavedSlots [1,2,3,4] mem
        (replace (replace m (.localSlot 10) (iterator sources n (j+1)))
          (.localSlot 11) (aliasItem sources j)) :=
      ((kept.thin (other := [1,2,3,4]) (by decide)).write _ (by decide)).write _ (by decide)
    exact ⟨⟨cursor.toAliasData.kept save (by decide),
      (save.slot_eq (by decide)).trans cursor.acc,rfl⟩,rfl⟩
  rw [ite_eq_right lt] at changes
  simp only [ite_eq_right lt]
  have written : m = out := Option.some.inj changes
  rw [←written]
  exact ⟨st.acc,rfl⟩

theorem AliasCursor.append (cursor : AliasCursor sources maskPtr cells n roots grid retained j mem)
    (methods : AliasMethods lib ops₁) (step : Transition lib 72 43 mem after)
    (index : mem (.localSlot 15) = .bits i) :
    AliasCursor sources maskPtr cells n roots grid (retained ++ [i]) j after := by
  have wire : Wired 72 43 mem [localPointer 4,.bits i] aliasKeep := by
    rw [←overwrite index]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨m,out,ans,kept,ret,changes,post⟩ := alias_update (fn := 696) (d := 67)
    step methods.append rfl wire
  have st := cursor.kept kept (by decide)
  rw [localPointer,pushSources,Addr.load,st.acc] at ret
  have eq : (⟨.tuple [],[.update (.arg 0)
      (.vector (retained.map Datum.bits ++ [.bits i]))]⟩ : Reply) = ans := Option.some.inj ret
  subst ans
  have wrote : replace m (.localSlot 4) (.vector (retained.map Datum.bits ++ [.bits i])) = out :=
    Option.some.inj changes
  rw [post,←wrote]
  have save : SavedSlots [1,2,3,10] mem
      (replace (replace m (.localSlot 4) (.vector (retained.map Datum.bits ++ [.bits i])))
        (.localSlot 67) (.tuple [])) :=
    ((kept.thin (other := [1,2,3,10]) (by decide)).write _ (by decide)).write _ (by decide)
  exact ⟨cursor.toAliasData.kept save (by decide),by rw [aliasVector,List.map_append]; rfl,
    (save.slot_eq (by decide)).trans cursor.pos⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
