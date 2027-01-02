module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraOrigin

@[expose] public section
/-! Follow the submitted lookup record and unmasked mode across preflight and the registry loops. -/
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
def algebraCell (g : AlgebraArgs) : Datum :=
  .data 245 none [.vector g.mults,.vector g.top,.vector g.layers,.vector g.sources,.tuple []]

structure AlgebraEntry (g : AlgebraArgs) (ℓ tx : Nat) (m : Heap) : Prop where
  proof : m (.localSlot 6) = .pointer g.proof none
  txRef : m (.localSlot 1) = txCell tx
  plain : m (.localSlot 7) = noMasks
  atRoot : base g.proof = some (.allocation ℓ)
  apart₀ : tx ≠ ℓ
  record : g.proof.load m = some (algebraCell g)

theorem same_root_read {r : Root} (loc : base ptr = some r) (cell : after r = mem r) :
    ptr.load after = ptr.load mem := by
  induction ptr with
  | root a =>
    have eq : a = r := Option.some.inj loc
    subst a
    rw [Addr.load,Addr.load,cell]
  | staticText => rfl
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih =>
    rw [Addr.load,Addr.load,ih loc]

theorem AlgebraEntry.live (st : AlgebraEntry g ℓ tx mem) (ver : Entry) :
    RowLive (algebraFor ver) ℓ tx mem := by
  refine ⟨?_,st.txRef,st.apart₀⟩
  have d : rowSlot (algebraFor ver) = 6 := by cases ver <;> rfl
  rw [d,atRow,st.proof]
  exact st.atRoot

theorem AlgebraEntry.held (st : AlgebraEntry g ℓ tx mem)
    (save : RowKept keep ℓ mem after) (cells : [1,6,7].all keep.contains = true) :
    AlgebraEntry g ℓ tx after := by
  have yes : ∀ d ∈ [1,6,7], d ∈ keep := fun d h =>
    List.contains_iff_mem.mp (List.all_eq_true.mp cells _ h)
  exact ⟨(save.slot_eq (yes 6 (by decide))).trans st.proof,
    (save.slot_eq (yes 1 (by decide))).trans st.txRef,
    (save.slot_eq (yes 7 (by decide))).trans st.plain,st.atRoot,st.apart₀,
    (same_root_read st.atRoot save.cell).trans st.record⟩

def algebraStart := [1,2,3,4,5,6,7]

set_option maxHeartbeats 58000000 in
theorem algebra_start_guard (ver : Entry) :
    (rowPrior (algebraFor ver)).all
      (guarded algebraStart (rowMutable (algebraFor ver)) (algebraFor ver)) = true := by
  cases ver <;> decide +kernel

theorem AlgebraEntry.prefix (st : AlgebraEntry g ℓ tx origin)
    (safe : RowStorage lib) (reach : Before lib (algebraFor ver) j origin mem)
    (pc : j ∈ rowPrior (algebraFor ver) ∨ j = 86) :
    RowKept algebraStart ℓ origin mem := by
  have active : algebraFor ver ∈ rowFrames := by cases ver <;> decide
  have checked := List.all_eq_true.mp row_regions _ active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  have loc : inInterval (rowPrior (algebraFor ver)) (rowEnd (algebraFor ver)) j = true := by
    rcases pc with old | rfl
    · simp [inInterval,old]
    cases ver <;> rfl
  refine row_last (F := RowKept algebraStart ℓ origin)
    (row_history reach loc checked.1.2 (algebra_bound ver) (RowKept.refl _ _ _) ?_)
  intro j m t zone history kept trn
  have held := (st.held kept (by decide)).live ver
  have ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (algebra_start_guard ver) _ zone)
  refine kept.trans (row_transition trn (by cases ver <;> decide) held.proof
    (safe.protects zone (by cases ver <;> decide)) safe.clean ?_ code)
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · exact held.borrowed safe history (fun _ h => (st.held h (by decide)).live ver)
      active (List.contains_iff_mem.mp loan)
  exact no_row_loans empty

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
