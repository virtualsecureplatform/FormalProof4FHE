module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraRetained

@[expose] public section
/-! Carry the canonical request vector and its slice across both verifier scans. -/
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
def algebraScans := requestChecks ++ [29,31,33,36,40,45,49,52,56,60,64,69,73,76,80,82,85]

set_option maxHeartbeats 86000000 in
theorem algebra_scans (ver : Entry) :
    tracedInterval (algebraFor ver) 22 29 requestChecks = true ∧
    tracedInterval (algebraFor ver) 22 86 algebraScans = true ∧
    algebraScans.all (fun j => (rowPrior (algebraFor ver)).contains j &&
      guarded [6,8,27] [29] (algebraFor ver) j) = true := by
  cases ver <;> decide +kernel

structure AlgebraRequests (g : AlgebraArgs) (m : Heap) : Prop where
  rows : m (.localSlot 8) = .vector g.rows
  view : m (.localSlot 27) = endView algebraRequests g.rows

theorem AlgebraRequests.moved
    (reader : ReadOnlyAt lib (algebraFor ver) 22 derefVec)
    (run : Transition lib (algebraFor ver) 22 mem after)
    (stored : mem (.localSlot 8) = .vector g.rows) :
    AlgebraRequests g after := by
  obtain ⟨mid,ev,step⟩ := pure_step (d := 27) (fn := 1331) run reader (by cases ver <;> rfl)
  have ref : mid (.localSlot 28) = localPointer 8 :=
    step.ops.set (idx := 6) (len := 1) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have live := ((step.saved [8] (by cases ver <;> rfl)).slot_eq List.mem_cons_self).trans stored
  have sent := (step.moved 0 28 (by cases ver <;> rfl)).trans (congrArg some ref)
  refine ⟨?_,step.view_at sent (factor_load live)⟩
  rw [step.post]
  exact (away (by decide)).trans live

theorem AlgebraEntry.requests
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib)
    (reader : ReadOnlyAt lib (algebraFor ver) 22 derefVec)
    (rows : ∀ m, Before lib (algebraFor ver) 22 origin m → m (.localSlot 8) = .vector g.rows)
    (prior : Before lib (algebraFor ver) dst origin mem) (pc : dst = 29 ∨ dst = 86) :
    AlgebraRequests g mem := by
  obtain ⟨first,second,rest⟩ := algebra_scans ver
  obtain ⟨pcs,route,idle,sub⟩ : ∃ pcs, tracedInterval (algebraFor ver) 22 dst pcs = true ∧
      inInterval pcs dst 0 = false ∧ ∀ j ∈ pcs, j ∈ algebraScans := by
    rcases pc with rfl | rfl
    · exact ⟨_,first,rfl,fun _ h => List.mem_append_left _ h⟩
    exact ⟨_,second,rfl,fun _ h => h⟩
  refine interval_fact prior route (algebra_bound ver) idle
    (fun m _ seen step => AlgebraRequests.moved reader step (rows m seen)) ?_
  intro j m t member earlier current step
  have ok := List.all_eq_true.mp rest _ (sub j member)
  simp only [guarded,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    List.mem_singleton] at ok
  obtain ⟨here,code,loan⟩ := ok
  have live := (st.held (st.prefix safe earlier (.inl here)) (by decide)).live ver
  have ref : atRow 6 ℓ m := by cases ver <;> exact live.proof
  have loans : RowLoans (algebraFor ver) j ℓ [6,8,27] m := by
    rcases loan with rfl | empty
    · refine live.immediate (d := 80) (off := 5) (by cases ver <;> rfl)
        (by cases ver <;> rfl) (by cases ver <;> rfl) ?_
      intro _ eq
      rw [←overwrite eq]
      cases ver <;> rfl
    exact no_row_loans empty
  have effect := safe.protects (keep := [6,8,27]) here (by cases ver <;> decide)
  have slot : rowSlot (algebraFor ver) = 6 := by cases ver <;> rfl
  rw [slot] at effect
  have kept := row_transition step (by decide) ref effect safe.clean loans code
  exact ⟨(kept.slot_eq (by decide)).trans current.rows,
    (kept.slot_eq (by decide)).trans current.view⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
