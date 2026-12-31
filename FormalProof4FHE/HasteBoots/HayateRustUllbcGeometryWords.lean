module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometrySelect

@[expose] public section
/-!
# The release word comparisons implement the source and helper predicates
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryWords

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

open HayateRustUllbcEval (unsigned nextPower)
open HayateRustWordEval (flag flag_eq)

theorem small_log {k : Nat} (small : k < 2^64) : k.log2 < 64 := by
  by_cases zero : k = 0
  · subst k; decide
  exact (Nat.log2_lt zero).mpr small

theorem fits (st : Stored x base) (lt : n < 4) : x.dimAt n < 2^64 := by
  have h₁ : short x.n x.width < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide : 0 < 2^64))
  have h₂ : nextPower x.lwe < 2^64 := by
    rw [nextPower]
    split
    · decide
    exact Nat.mod_lt _ (by decide)
  have a := small_log h₁
  have b := small_log h₂
  have c := small_log (show x.width < 2^64 from (st.small 0 (by decide)).1)
  have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases each with rfl|rfl|rfl|rfl
  · change (short x.n x.width).log2 + (nextPower x.lwe).log2 < _
    omega
  · change (short x.n x.width).log2 + (nextPower x.lwe).log2 + x.width.log2 < _
    omega
  · change (short x.n x.width).log2 < _
    omega
  change (short x.n x.width).log2 + x.width.log2 < _
  omega

def lane (n : Nat) := BitVec.ofNat 64 n

theorem recover (lt : n < 2^64) : (lane n).toNat = n := Nat.mod_eq_of_lt lt

theorem eq_iff {m : Nat} (hn : n < 2^64) (hm : m < 2^64) :
    lane n = lane m ↔ n = m := by
  refine ⟨fun h => ?_,congrArg lane⟩
  rw [← recover hn,← recover hm,h]

def equalWord (n m : Nat) := (flag (lane n == lane m)).toNat
def differentWord (n m : Nat) := (flag (lane n != lane m)).toNat
def upperWord (n m : Nat) := (flag (decide ((lane n).toNat ≤ (lane m).toNat))).toNat
def aboveWord (n : Nat) := (flag (decide ((lane n).toNat > (lane 0).toNat))).toNat

theorem eq_flag (st : Stored x base) (lt : n < 4) (eq : n % 2 = 0) :
    Datum.bits (equalWord (x.rows n).width x.width) = widthFlag x n := by
  have iff₀ := eq_iff (st.small n lt).1 (show x.width < 2^64 from (st.small 0 (by decide)).1)
  rw [equalWord,flag_eq,widthFlag,Wide,ite_eq_left eq]
  by_cases h : (x.rows n).width = x.width
  · rw [ite_eq_left h,beq_iff_eq.mpr (iff₀.mpr h)]
    rfl
  rw [ite_eq_right h,beq_eq_false_iff_ne.mpr (mt iff₀.mp h)]
  rfl

theorem le_flag (st : Stored x base) (lt : n < 4)
    (ne : n % 2 ≠ 0) (pos : 0 < (x.rows n).width) :
    Datum.bits (upperWord (x.rows n).width x.width) = widthFlag x n := by
  rw [upperWord,flag_eq,recover (st.small n lt).1,
    recover (show x.width < 2^64 from (st.small 0 (by decide)).1),widthFlag,Wide,ite_eq_right ne]
  by_cases h : (x.rows n).width ≤ x.width <;> simp [pos,h]

theorem pos_flag (st : Stored x base) (lt : n < 4) :
    aboveWord (x.rows n).width = if 0 < (x.rows n).width then 1 else 0 := by
  rw [aboveWord,flag_eq,recover (st.small n lt).1,recover (by decide : 0 < 2^64)]
  by_cases h : 0 < (x.rows n).width <;> simp [h]

theorem ne_flag (st : Stored x base) (lt : n < 4) :
    differentWord (x.rows n).vars (x.dimAt n) =
      if (x.rows n).vars = x.dimAt n then 0 else 1 := by
  have iff₀ := eq_iff (st.small n lt).2 (fits st lt)
  rw [differentWord,flag_eq]
  by_cases h : (x.rows n).vars = x.dimAt n
  · simp [h]
  rw [ite_eq_right h]
  simp [mt iff₀.mp h]

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryWords
