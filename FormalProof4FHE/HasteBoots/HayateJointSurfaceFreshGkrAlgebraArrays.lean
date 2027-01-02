module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraLengths

@[expose] public section
/-! Check the proof depth and the source array against the two reached lengths -/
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
set_option maxRecDepth 62000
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
variable {total : List Datum → List Datum → Nat → Option Bool}


theorem AlgebraBudget.layers_size
    (st : AlgebraBudget g n j d mem) (calls : SizeChecks lib (algebraFor ver) total)
    (clean : lib.cleanup = Parents.discard)
    (read : Transition lib (algebraFor ver) 56 mem m₀)
    (other₀ : Transition lib (algebraFor ver) 60 m₀ m₁)
    (edge : OnEdge lib (algebraFor ver) 64 69 m₁ after) :
    AlgebraBudget g n j d after ∧ g.layers.length = (n-1) := by
  have hp := st.input.ready
  have wire : Wired (algebraFor ver) 56 mem [.pointer (lookupField g.proof 2) none] [] := by
    rw [←overwrite hp.proof]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have sig : producer (algebraFor ver) 56 = some (100,1343) := by cases ver <;> rfl
  have first := calls.layers.vec_length read sig wire hp.layers.outer hp.layers.read
  obtain ⟨_,_,call⟩ := pure_step read calls.layers sig
  have mid₀ := st.kept (call.kept (by cases ver <;> rfl) (by decide))
  have second : Wired (algebraFor ver) 60 m₀ [.bits n,.bits 1] (100::budgetKeep) := by
    rw [←overwrite mid₀.input.dimension]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,save,result₀⟩ := calls.subtract.apply_wired other₀
    (d := 102) (fn := 500) (by cases ver <;> rfl) second (by decide)
  have now := mid₀.kept (save.thin (List.subset_cons_of_subset _ (by exact fun _ h => h)))
  have lhs : Loop.Word m₁ 100 g.layers.length :=
    ⟨(save.slot_eq (by decide)).trans first.1,first.2⟩
  have rhs : Loop.Word m₁ 102 (n-1) := by
    have := now.input.small
    exact ⟨(Option.some.inj result₀).symm,by omega⟩
  refine ⟨now.kept (quiet_saved edge.transition clean (by cases ver <;> rfl)
    (by cases ver <;> rfl)),?_⟩
  apply edge.equal_words (slot := 99) (algebra_bound ver) (by cases ver <;> decide +kernel)
    _ lhs.2 rhs.2
  rw [←lhs.store,←rhs.store]
  cases ver <;> rfl

theorem AlgebraBudget.sources_size
    (st : AlgebraBudget g n j d mem) (calls : SizeChecks lib (algebraFor ver) total)
    (clean : lib.cleanup = Parents.discard)
    (read : Transition lib (algebraFor ver) 69 mem m₀)
    (other₀ : Transition lib (algebraFor ver) 73 m₀ m₁)
    (edge : OnEdge lib (algebraFor ver) 76 80 m₁ after) :
    AlgebraBudget g n j d after ∧ g.sources.length = d := by
  have hp := st.input.ready
  have wire : Wired (algebraFor ver) 69 mem [.pointer (lookupField g.proof 3) none] [] := by
    rw [←overwrite hp.proof]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have sig : producer (algebraFor ver) 69 = some (105,153) := by cases ver <;> rfl
  have first := calls.values.vec_length read sig wire hp.sources.outer hp.sources.read
  obtain ⟨_,_,call⟩ := pure_step read calls.values sig
  have mid₀ := st.kept (call.kept (by cases ver <;> rfl) (by decide))
  obtain ⟨ptr,pool⟩ := mid₀.input.pool
  obtain ⟨m,ev,op⟩ := pure_step (d := 107)
    (fn := if algebraFor ver = 23 then 399 else 1713) other₀ calls.sources
    (by cases ver <;> rfl)
  have slice : m (.localSlot 108) = .pointer ptr (some d) := by
    cases ver
    · exact op.ops.slice (lo := 3) (a := 19372) (b := 7566) (c := 533) (e := 46822)
        pool rfl rfl
    all_goals exact op.ops.slice (lo := 3) (a := 54342) (b := 40771) (c := 533) (e := 54392) pool rfl rfl
  have sent := (op.moved 0 108 (by cases ver <;> rfl)).trans (congrArg some slice)
  have save := op.kept (keep := 105::budgetKeep) (by cases ver <;> rfl) (by decide)
  have now := mid₀.kept (save.thin (List.subset_cons_of_subset _ (by exact fun _ h => h)))
  have lhs : Loop.Word m₁ 105 g.sources.length :=
    ⟨(save.slot_eq (by decide)).trans first.1,first.2⟩
  have rhs : Loop.Word m₁ 107 d := by
    have r := op.answer
    generalize ev.request.values = vals at sent r
    cases vals with
    | nil => contradiction
    | cons head tail =>
      have eq : head = _ := Option.some.inj sent
      subst head
      cases tail
      · simp only [sliceSize] at r
        split at r
        · exact ⟨op.stored.trans (Option.some.inj r).symm,by assumption⟩
        contradiction
      contradiction
  refine ⟨now.kept (quiet_saved edge.transition clean (by cases ver <;> rfl)
    (by cases ver <;> rfl)),?_⟩
  apply edge.equal_words (slot := 104) (algebra_bound ver) (by cases ver <;> decide +kernel)
    _ lhs.2 rhs.2
  rw [←lhs.store,←rhs.store]
  cases ver <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
