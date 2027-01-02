module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasExtend

@[expose] public section
/-! Prove coverage on every successful return of the direct source coalescer. -/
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
def aliasResult (is : List Nat) := okValue 786 (aliasVector is)

theorem AliasMethods.finished (methods : AliasMethods lib ops₁)
    (run : AcceptsFrom lib 72 post 11 mem)
    (acc : mem (.localSlot 4) = aliasVector retained) :
    post (.localSlot 0) = aliasResult retained := by
  have rej := alias_errors methods.clean
  obtain ⟨_,a,r₁⟩ := rej.edge (k := 14) run (by decide +kernel)
  obtain ⟨_,b,r₂⟩ := rej.edge (k := 17) r₁ (by decide +kernel)
  have held := (unchanged_import a.transition methods.clean methods.finish rfl).trans
    (quiet_saved b.transition methods.clean rfl rfl)
  have end₀ := (held.slot_eq List.mem_cons_self).trans acc
  apply fixed_step (test := fun m => m (.localSlot 0) = aliasResult retained)
    (r₂.terminal rej.top (by decide +kernel))
  intro _ _ _
  rw [←overwrite end₀]
  exact ⟨_,_,rfl,rfl⟩

theorem AliasCursor.covered (st : AliasCursor sources maskPtr cells n roots grid retained j mem)
    (methods : AliasMethods lib ops₁) (sound : ops₁.Sound)
    (run : AcceptsFrom lib 72 post 9 mem)
    (limit : j ≤ n) (cover : ops₁.Cover roots grid retained j) :
    ∃ held, post (.localSlot 0) = aliasResult held ∧ ops₁.Cover roots grid held n := by
  induction dist : n - j using Nat.strong_induction_on generalizing j retained mem with
  | ind d ih =>
    have rej := alias_errors methods.clean
    obtain ⟨_,a,r₁⟩ := rej.edge (k := 10) run (by decide +kernel)
    obtain ⟨k,_,_,b,tail⟩ := rej.next (pcs := [11,12]) r₁ (by decide +kernel)
    have step := st.advance methods a.transition
    have saved := quiet_saved (keep := 11 :: aliasKeep) b.transition methods.clean rfl rfl
    by_cases lt : j < n
    · rw [ite_eq_left lt] at step
      have dst : k = 12 := by
        apply edge_fixed_next b
        intro _ _ _
        rw [←overwrite step.2]
        exact ⟨_,rfl⟩
      subst k
      obtain ⟨_,_,state,seen,done⟩ := (step.1.kept saved (by decide)).extend methods sound
        tail lt ((saved.slot_eq (by decide)).trans step.2) cover
      exact ih (n-(j+1)) (by omega) state done lt seen rfl
    rw [ite_eq_right lt] at step
    have dst : k = 11 := by
      apply edge_fixed_next b
      intro _ _ _
      rw [←overwrite step.2]
      exact ⟨_,rfl⟩
    subst k
    exact ⟨_,methods.finished tail ((saved.slot_eq (by decide)).trans step.1),
      (show j = n by omega) ▸ cover⟩

/-- Success covers every slot, even when the returned vector is shorter
    than the source array. There is no assumption on the pattern of repeats. -/
theorem AliasData.returned (st : AliasData sources maskPtr cells n roots grid mem)
    (methods : AliasMethods lib ops₁) (sound : ops₁.Sound)
    (run : AcceptsFrom lib 72 post 0 mem) :
    ∃ held, post (.localSlot 0) = aliasResult held ∧ ops₁.Cover roots grid held n := by
  obtain ⟨_,walk,rest⟩ := (alias_errors methods.clean).walk (pcs := [0,2,4,7,8])
    (dst := 9) run (by decide +kernel)
  exact (st.started methods walk).covered methods sound rest (Nat.zero_le _)
    (fun _ lt => (Nat.not_lt_zero _ lt).elim)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
