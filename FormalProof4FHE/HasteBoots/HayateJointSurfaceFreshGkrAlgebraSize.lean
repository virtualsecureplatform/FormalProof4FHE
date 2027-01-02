module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraPrepared

@[expose] public section
/-! Recover the exact 64-bit budget for the integer multiplicity test -/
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
open Loop (Word)

def checkBudget (total : List Datum → List Datum → Nat → Option Bool) : PureFn := fun m args => do
  let [rs,ms,.bits n] := args | none
  let requests ← borrowSlice m rs
  let counts ← borrowSlice m ms
  return .bits (← total requests counts n).toNat

structure SizeChecks (lib : Imports S) (i : Nat)
    (total : List Datum → List Datum → Nat → Option Bool) : Prop where
  rows : ReadOnlyAt lib i 22 derefVec
  evals : ReadOnlyAt lib i 49 vecLen
  layers : ReadOnlyAt lib i 56 vecLen
  subtract : ReadOnlyAt lib i 60 saturatingSub
  values : ReadOnlyAt lib i 69 vecLen
  sources : ReadOnlyAt lib i 73 sliceSize
  counts : ReadOnlyAt lib i 80 derefVec
  budget : ReadOnlyAt lib i 82 (checkBudget total)

structure AlgebraSize (g : AlgebraArgs) (n j d : Nat) (m : Heap) : Prop where
  ready : AlgebraReady g m
  dimension : m (.localSlot 74) = .bits n
  jobs : Loop.Word m 76 j
  pool : ∃ ptr, m (.localSlot 3) = .pointer ptr (some d)
  small : n < 64
  lanes : m (.localSlot 75) = .bits 8

def sizeKeep := 76 :: algebraKeep
def budgetKeep := 93 :: sizeKeep

theorem AlgebraSize.kept (st : AlgebraSize g n j d mem)
    (save : SavedSlots sizeKeep mem after) : AlgebraSize g n j d after := by
  obtain ⟨ptr,pool⟩ := st.pool
  exact ⟨st.ready.kept (save.thin (List.subset_cons_of_subset _ (by exact fun _ h => h))),
    (save.slot_eq (by decide)).trans st.dimension,
    ⟨(save.slot_eq (by decide)).trans st.jobs.1,st.jobs.2⟩,
    ⟨ptr,(save.slot_eq (by decide)).trans pool⟩,st.small,(save.slot_eq (by decide)).trans st.lanes⟩

def shiftedOne (n : Nat) := ((BitVec.ofNat 64 1) <<< ((BitVec.ofNat 64 n).toNat % 64)).toNat

theorem shifted_one (small : n < 64) : shiftedOne n = 2^n := by
  have bound : n < 2^64 := by omega
  simp only [shiftedOne,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt small,Nat.shiftLeft_eq,Nat.mod_eq_of_lt
    (by decide : 1 < 2^64),one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)

theorem AlgebraSize.shift (st : AlgebraSize g n j d mem)
    (local₀ : Locals (algebraFor ver) 49 mem after) :
    after (.localSlot 93) = .bits (2^n) := by
  rw [←shifted_one st.small]
  apply local₀.extract (lo := 5) (len := 2) st.dimension (by cases ver <;> rfl)
  intro _ live
  rw [←overwrite live]
  cases ver <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
