module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasRows

@[expose] public section
/-! Use the successful branch to recover equality for the exact pair of rows. -/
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
theorem AliasData.comparison (data : AliasData sources maskPtr cells n roots grid mem)
    (methods : AliasMethods lib ops₁) (step : Transition lib 72 49 mem m₁)
    (edge : OnEdge lib 72 50 51 m₁ after) (prior : k < n) (current : j < n)
    (first : mem (.localSlot 50) = endView (aliasRow cells n k) (grid k))
    (second : mem (.localSlot 58) = endView (aliasRow cells n j) (grid j)) :
    SavedSlots aliasKeep mem after ∧ ops₁.same (grid k) (grid j) = some true := by
  obtain ⟨m,e,call⟩ := pure_step (d := 49) (fn := 2004) step methods.same rfl
  have keep := call.kept (keep := aliasKeep) rfl (by decide)
  refine ⟨keep.trans (quiet_saved edge.transition methods.clean rfl rfl),?_⟩
  have lo : m (.localSlot 50) = endView (aliasRow cells n k) (grid k) :=
    ((call.ops.kept (keep := [50]) rfl).slot_eq List.mem_cons_self).trans first
  have hi : m (.localSlot 57) = endView (aliasRow cells n j) (grid j) :=
    call.ops.slice (lo := 0) (a := 54946) (b := 1371) (c := 533) (e := 23519) second rfl rfl
  have a := (call.moved 0 50 rfl).trans (congrArg some lo)
  have b := (call.moved 1 57 rfl).trans (congrArg some hi)
  have saved := call.saved aliasKeep rfl
  have left : borrowSlice e.taken (endView (aliasRow cells n k) (grid k)) = some (grid k) :=
    vector_view ((data.row k prior).saved saved).read
  have right : borrowSlice e.taken (endView (aliasRow cells n j) (grid j)) = some (grid j) :=
    vector_view ((data.row j current).saved saved).read
  have result := call.answer
  unfold aliasCompare at result
  split at result <;> try contradiction
  next u v eq =>
    rw [eq] at a b
    have one : u = _ := Option.some.inj a
    have two : v = _ := Option.some.inj b
    simp only [one,two,left,right,Option.bind_eq_bind,Option.bind_some] at result
    obtain ⟨ok,pass,out⟩ := Option.bind_eq_some_iff.mp result
    cases ok
    · have bad : m₁ (.localSlot 49) = .bits 0 := call.stored.trans (Option.some.inj out).symm
      have stop : 51 = 52 := edge_fixed_next edge (by intro _ _ _; rw [←overwrite bad]; exact ⟨_,rfl⟩)
      contradiction
    exact pass

theorem AliasData.same_row (data : AliasData sources maskPtr cells n roots grid mem)
    (methods : AliasMethods lib ops₁) (run : AcceptsFrom lib 72 post 42 mem)
    (prior : k < n) (current : j < n) (pos : mem (.localSlot 15) = .bits j)
    (idx : mem (.localSlot 40) = aliasOption (some k)) :
    ops₁.same (grid k) (grid j) = some true ∧
      ∃ m, SavedSlots aliasKeep mem m ∧ AcceptsFrom lib 72 post 9 m := by
  have rej := alias_errors methods.clean
  obtain ⟨_,a,r₁⟩ := rej.edge (k := 44) run (by decide +kernel)
  obtain ⟨_,b,r₂⟩ := rej.edge (k := 46) r₁ (by decide +kernel)
  obtain ⟨_,c,r₃⟩ := rej.edge (k := 48) r₂ (by decide +kernel)
  obtain ⟨_,d,r₄⟩ := rej.edge (k := 49) r₃ (by decide +kernel)
  obtain ⟨_,e,r₅⟩ := rej.edge (k := 50) r₄ (by decide +kernel)
  obtain ⟨_,f,r₆⟩ := rej.edge (k := 51) r₅ (by decide +kernel)
  obtain ⟨_,g,tail⟩ := rej.walk (pcs := [51,47]) (dst := 9) r₆ (by decide +kernel)
  obtain ⟨s₁,index⟩ := alias_existing methods a.transition idx
  obtain ⟨s₂,ref⟩ := (data.kept s₁ (by decide)).prior_view methods b.transition prior index
  have saved := s₁.trans s₂
  obtain ⟨s₃,left,current₀⟩ := alias_comparison methods c.transition ref
    ((saved.slot_eq (by decide)).trans pos)
  have before₀ := (saved.thin (by decide)).trans s₃
  obtain ⟨s₄,right⟩ := (data.kept before₀ (by decide)).current_view methods d.transition current current₀
  have before := before₀.trans (s₄.thin (by decide))
  obtain ⟨s₅,check⟩ := (data.kept before (by decide)).comparison methods e.transition f prior current
    ((s₄.slot_eq (by decide)).trans left) right
  obtain ⟨_,k₁,k₂⟩ := g.uncons
  exact ⟨check,_,((before.trans s₅).trans (quiet_saved k₁ methods.clean rfl rfl)).trans
    (quiet_saved k₂.single methods.clean rfl rfl),tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
