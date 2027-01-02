module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasCompared

@[expose] public section
/-! Extend coverage of the processed prefix by insertion or a checked alias. -/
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
theorem AliasCursor.select (st : AliasCursor sources maskPtr cells n roots grid retained (j+1) mem)
    (methods : AliasMethods lib ops₁) (sound : ops₁.Sound)
    (run : AcceptsFrom lib 72 post 12 mem)
    (lt : j < n) (item : mem (.localSlot 11) = aliasItem sources j) :
    ∃ out m, AliasCursor sources maskPtr cells n roots grid retained (j+1) m ∧
      m (.localSlot 15) = .bits j ∧ m (.localSlot 40) = aliasOption out ∧
      AliasChoice roots n retained j out ∧
      AcceptsFrom lib 72 post (if out.isSome then 42 else 43) m := by
  have rej := alias_errors methods.clean
  obtain ⟨_,a,r₁⟩ := rej.edge (k := 15) run (by decide +kernel)
  obtain ⟨_,_,_,b,r₂⟩ := rej.next (pcs := [18,19]) r₁ (by decide +kernel)
  obtain ⟨rfl,live,pos,obj⟩ := st.item methods lt item a.transition b
  obtain ⟨_,s₁,r₃⟩ := methods.uniform r₂
  obtain ⟨_,c,r₄⟩ := rej.edge (k := 39) r₃ (by decide +kernel)
  obtain ⟨_,d,r₅⟩ := rej.edge (k := 41) r₄ (by decide +kernel)
  obtain ⟨k,_,_,e,tail⟩ := rej.next (pcs := [42,43]) r₅ (by decide +kernel)
  obtain ⟨s₂,src,view⟩ := (live.kept s₁ (by decide)).held_view methods c.transition
  have kept := s₁.trans s₂
  obtain ⟨s₃,out,answer,selected⟩ := (live.kept kept (by decide)).search sound
    ((kept.slot_eq (by decide)).trans obj) lt methods d.transition src view
  have dir : k = if out.isSome then 42 else 43 := by
    apply edge_fixed_next e
    intro _ _ _
    rw [←overwrite answer]
    cases out <;> exact ⟨_,rfl⟩
  have s₄ := quiet_saved (keep := 40 :: aliasLive) e.transition methods.clean rfl rfl
  have save := (kept.trans s₃).trans (s₄.thin (by decide))
  exact ⟨out,_,live.kept save (by decide),(save.slot_eq (by decide)).trans pos,
    (s₄.slot_eq (by decide)).trans answer,selected,dir ▸ tail⟩

theorem AliasCursor.extend (st : AliasCursor sources maskPtr cells n roots grid retained (j+1) mem)
    (methods : AliasMethods lib ops₁) (sound : ops₁.Sound)
    (run : AcceptsFrom lib 72 post 12 mem) (lt : j < n)
    (item : mem (.localSlot 11) = aliasItem sources j)
    (cover : ops₁.Cover roots grid retained j) :
    ∃ m held, AliasCursor sources maskPtr cells n roots grid held (j+1) m ∧
      ops₁.Cover roots grid held (j+1) ∧ AcceptsFrom lib 72 post 9 m := by
  obtain ⟨out,m,live,pos,choice,ok,tail⟩ := st.select methods sound run lt item
  cases out with
  | none =>
    obtain ⟨_,walk,done⟩ := (alias_errors methods.clean).walk (pcs := [43,45,47])
      (dst := 9) tail (by decide +kernel)
    obtain ⟨_,write,rest⟩ := walk.uncons
    obtain ⟨_,a,b⟩ := rest.uncons
    have held := (quiet_saved (keep := aliasKeep) a methods.clean rfl rfl).trans
      (quiet_saved b.single methods.clean rfl rfl)
    exact ⟨_,_,(live.append methods write pos).kept held (by decide),cover.add,done⟩
  | some k =>
    obtain ⟨used,bound,id₀⟩ := ok
    obtain ⟨test,_,kept,done⟩ := live.toAliasData.same_row methods tail bound lt pos choice
    exact ⟨_,_,live.kept kept (by decide),cover.repeatAt used id₀ test,done⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
