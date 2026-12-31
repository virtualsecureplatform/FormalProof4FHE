module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLengths

@[expose] public section
/-!
# Identify all four machine-word branches without assuming any bounds checks
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenCompare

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → List Datum → Output}

def different (m n : Nat) :=
  (HayateRustWordEval.apply (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) .ne).toNat

theorem different_eq {m n : Nat} (l : m < 2^64) (r : n < 2^64) :
    different m n = (decide (m ≠ n)).toNat := by
  rw [different,HayateRustWordEval.apply,HayateRustWordEval.flag_eq]
  have iff : BitVec.ofNat 64 m = BitVec.ofNat 64 n ↔ m = n := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r]
  exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by rw [bne_iff_ne,decide_eq_true_iff,Ne,Ne,iff]))

def below (m n : Nat) :=
  (HayateRustWordEval.apply (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) .lt).toNat

theorem below_eq {m n : Nat} (l : m < 2^64) (r : n < 2^64) :
    below m n = (decide (m < n)).toNat := by
  rw [below,HayateRustWordEval.apply,HayateRustWordEval.flag_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r]

theorem same_count (ok : Stored x base) (fr : Frame x base mem)
    (lhs : mem (.localSlot 13) = .bits x.rows.length) (rhs : mem (.localSlot 15) = .bits x.ids.length)
    (ran : block h cleanup method (raw method 6) mem s = some r) :
    Frame x base r.heap ∧
      r.pc = some (if x.rows.length ≠ x.ids.length then 7 else 8) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite lhs,← overwrite rhs] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 6).exit = .bool (.move (.slot 12 2098)) 7 8 := rfl
  rw [term] at go
  have bits := different_eq ok.count ok.length
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : different x.rows.length x.ids.length = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢
  · have bit : different x.rows.length x.ids.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢

theorem has_next (ok : Stored x base) (fr : Cursor x base mem n ds)
    (le : n ≤ x.ids.length)
    (lhs : mem (.localSlot 23) = .bits n) (rhs : mem (.localSlot 24) = .bits x.ids.length)
    (ran : block h cleanup method (raw method 16) mem s = some r) :
    Cursor x base r.heap n ds ∧
      r.pc = some (if n < x.ids.length then 19 else 20) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite lhs,← overwrite rhs] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 16).exit = .bool (.move (.slot 22 2098)) 19 20 := rfl
  rw [term] at go
  have bits := below_eq (Nat.lt_of_le_of_lt le ok.length) ok.length
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : below n x.ids.length = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢
  · have bit : below n x.ids.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢

theorem same_width (ok : Stored x base) (fr : Cursor x base mem n ds)
    (hx : row ∈ x.rows) (at₀ : mem (.localSlot 26) = .pointer (x.atRow n) none)
    (lhs : mem (.localSlot 31) = .bits row.length)
    (ran : block h cleanup method (raw method 23) mem s = some r) :
    Cursor x base r.heap n ds ∧ r.heap (.localSlot 26) = .pointer (x.atRow n) none ∧
      r.pc = some (if row.length ≠ x.width then 25 else 26) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite lhs,← overwrite fr.width] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 23).exit = .bool (.move (.slot 30 2098)) 25 26 := rfl
  rw [term] at go
  have bits := different_eq (ok.widths row hx) ok.width
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : different row.length x.width = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,rfl,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,at₀,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢
  · have bit : different row.length x.width = 1 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,rfl,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,at₀,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢

theorem all_visited (ok : Stored x base) (fr : Cursor x base mem n ds)
    (le : n ≤ x.ids.length)
    (lhs : mem (.localSlot 47) = .bits n) (rhs : mem (.localSlot 48) = .bits x.ids.length)
    (ran : block h cleanup method (raw method 24) mem s = some r) :
    Cursor x base r.heap n ds ∧
      r.pc = some (if n ≠ x.ids.length then 27 else 28) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite lhs,← overwrite rhs] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 24).exit = .bool (.move (.slot 46 2098)) 27 28 := rfl
  rw [term] at go
  have bits := different_eq (Nat.lt_of_le_of_lt le ok.length) ok.length
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : different n x.ids.length = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢
  · have bit : different n x.ids.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
    rw [bits] at bit
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,?_⟩
    · intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
    rw [pos]
    split <;> rename_i eq₀ <;> simp [eq₀] at bit ⊢

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenCompare
