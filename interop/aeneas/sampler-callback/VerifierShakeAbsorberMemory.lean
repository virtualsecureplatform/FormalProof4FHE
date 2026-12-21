import Mathlib.Data.List.OfFn

namespace VerifierShakeAbsorberMemory

/-- The initialized bytes of the x86-64 SHAKE absorber. The final seven
bytes of the 352-byte allocation are structure padding. -/
abbrev LiveBytes := Fin 345 → UInt8

def zeroRange (state : LiveBytes) (first count : Nat) : LiveBytes :=
  fun i => if first ≤ i.val ∧ i.val < first + count then 0 else state i

def copyRange (dst src : LiveBytes) (first count : Nat) : LiveBytes :=
  fun i => if first ≤ i.val ∧ i.val < first + count then src i else dst i

def writeRoundCount (state : LiveBytes) : LiveBytes :=
  fun i => if 200 ≤ i.val ∧ i.val < 208 then
    if i.val = 200 then 24 else 0
  else state i

def initAbsorber (dst : LiveBytes) : LiveBytes :=
  writeRoundCount (zeroRange (zeroRange dst 0 200) 208 137)

def clone (dst src : LiveBytes) : LiveBytes :=
  copyRange (copyRange (copyRange dst src 208 136) src 0 208) src 344 1

/-- Initialization clears all live data except the little-endian
round count. The result is independent of the destination contents. -/
theorem initialize_exact (dst : LiveBytes) :
    initAbsorber dst = fun i => if i.val = 200 then 24 else 0 := by
  funext i
  have limit := i.isLt
  unfold initAbsorber writeRoundCount zeroRange
  split <;> split <;> repeat' first | rfl | split | omega

/-- The emitted clone preserves every lane, the pending input buffer,
the round count and the absorption cursor. -/
theorem clone_exact (dst src : LiveBytes) : clone dst src = src := by
  funext i
  have limit := i.isLt
  unfold clone copyRange
  split <;> repeat' first | rfl | split | omega

abbrev RateBlock := Fin 136 → UInt8

/-- The checked finalizer clears the unused buffer tail, stores SHAKE's
domain suffix, then sets the high bit of the last rate byte. -/
def padFinalBlock (buffer : RateBlock) (cursor : Fin 136) : RateBlock :=
  fun i =>
    let cleared := if cursor.val ≤ i.val then 0 else buffer i
    let marked := if i = cursor then 31 else cleared
    if i.val = 135 then marked ||| 128 else marked

theorem final_block_exact (buffer : RateBlock) (cursor i : Fin 136) :
    padFinalBlock buffer cursor i =
      if i.val < cursor.val then buffer i
      else if i = cursor then (if i.val = 135 then 159 else 31)
      else if i.val = 135 then 128 else 0 := by
  have cursorLimit := cursor.isLt
  have indexLimit := i.isLt
  unfold padFinalBlock
  dsimp only
  by_cases start : i = cursor
  · subst cursor
    by_cases endByte : i.val = 135 <;>
      simp [endByte]; decide
  · by_cases last : i.val = 135
    · have after : cursor.val ≤ i.val := by omega
      have notBefore : ¬ i.val < cursor.val := by omega
      simp only [ite_eq_left last, ite_eq_right start, ite_eq_left after, ite_eq_right notBefore]
      decide
    · by_cases before : i.val < cursor.val
      · have notAfter : ¬ cursor.val ≤ i.val := by omega
        simp [last, start, before, notAfter]
      · have after : cursor.val ≤ i.val := by omega
        simp [last, start, before, after]

abbrev Lanes := Fin 25 → BitVec 64

def mixLaneRange (input before : Lanes) (start count : Nat) : Lanes :=
  fun i => if start ≤ i.val ∧ i.val < start + count
    then before i ^^^ input i else before i

/-- LTO emits four vector XOR stores followed by the last scalar lane. -/
def linkedFinalizerMix (input before : Lanes) : Lanes :=
  let step := mixLaneRange input
  step (step (step (step (step before 0 4) 4 4) 8 4) 12 4) 16 1

/-- The linked stores XOR all 17 rate lanes and preserve all 8 capacity lanes. -/
theorem linked_finalizer_mix_exact (input before : Lanes) :
    linkedFinalizerMix input before = fun i =>
      if i.val < 17 then before i ^^^ input i else before i := by
  funext i
  unfold linkedFinalizerMix mixLaneRange
  split <;> repeat' first | rfl | split | omega


/-- Byte layout emitted by inlining initialization and the four online domain
updates. Slot and salt are already in memory byte order. -/
def onlineInit (slot : Fin 8 → UInt8) (salt : Fin 32 → UInt8) : LiveBytes :=
  fun i =>
    if i.val = 200 then 24
    else if i.val = 208 ∨ i.val = 249 then 1
    else if h : 209 ≤ i.val ∧ i.val < 217 then slot ⟨i.val - 209, by omega⟩
    else if h : 217 ≤ i.val ∧ i.val < 249 then salt ⟨i.val - 217, by omega⟩
    else if i.val = 344 then 42
    else 0

/-- In the linked verifier, the cursor is a constant 42 in each clone. -/
def cloneOnline (dst src : LiveBytes) : LiveBytes :=
  fun i => if i.val = 344 then 42 else copyRange (copyRange dst src 208 136) src 0 208 i

theorem online_init_fields (slot : Fin 8 → UInt8) (salt : Fin 32 → UInt8) :
    onlineInit slot salt ⟨208, by decide⟩ = 1 ∧
    (∀ i : Fin 8, onlineInit slot salt ⟨209 + i.val, by omega⟩ = slot i) ∧
    (∀ i : Fin 32, onlineInit slot salt ⟨217 + i.val, by omega⟩ = salt i) ∧
    onlineInit slot salt ⟨249, by decide⟩ = 1 ∧
    onlineInit slot salt ⟨344, by decide⟩ = 42 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · intro i
    have bound := i.isLt
    have rounds : ¬ 209 + i.val = 200 := by omega
    have tag : ¬ (209 + i.val = 208 ∨ 209 + i.val = 249) := by omega
    have inSlot : 209 ≤ 209 + i.val ∧ 209 + i.val < 217 := by omega
    simp only [onlineInit, ite_eq_right rounds, ite_eq_right tag, dite_eq_left inSlot]
    exact congrArg slot (Fin.ext (show 209 + i.val - 209 = i.val by omega))
  · intro i
    have bound := i.isLt
    have rounds : ¬ 217 + i.val = 200 := by omega
    have tag : ¬ (217 + i.val = 208 ∨ 217 + i.val = 249) := by omega
    have notSlot : ¬ (209 ≤ 217 + i.val ∧ 217 + i.val < 217) := by omega
    have inSalt : 217 ≤ 217 + i.val ∧ 217 + i.val < 249 := by omega
    simp only [onlineInit, ite_eq_right rounds, ite_eq_right tag, dite_eq_right notSlot,
      dite_eq_left inSalt]
    exact congrArg salt (Fin.ext (show 217 + i.val - 217 = i.val by omega))

theorem online_clone_exact (dst : LiveBytes) (slot : Fin 8 → UInt8) (salt : Fin 32 → UInt8) :
    cloneOnline dst (onlineInit slot salt) = onlineInit slot salt := by
  funext i
  by_cases cursor : i.val = 344
  · simp [cloneOnline, onlineInit, cursor]
  · have limit := i.isLt
    unfold cloneOnline copyRange
    simp only [ite_eq_right cursor]
    split <;> repeat' first | rfl | split | omega


def onlinePendingBytes (slot : Fin 8 → UInt8) (salt : Fin 32 → UInt8) : List UInt8 :=
  List.ofFn (n := 1 + (8 + (32 + 1))) fun i => onlineInit slot salt ⟨208 + i.val, by omega⟩

theorem online_pending_bytes_exact (slot : Fin 8 → UInt8) (salt : Fin 32 → UInt8) :
    onlinePendingBytes slot salt = [1] ++ (List.ofFn slot ++ (List.ofFn salt ++ [1])) := by
  obtain ⟨tag, slotBytes, saltBytes, phase, _⟩ := online_init_fields slot salt
  have one (f : Fin 1 → UInt8) : List.ofFn f = [f 0] := by
    rw [List.ofFn_succ, List.ofFn_zero]
  unfold onlinePendingBytes
  simp only [List.ofFn_add, one]
  change [onlineInit slot salt ⟨208, by decide⟩] ++
      (List.ofFn (fun i : Fin 8 => onlineInit slot salt ⟨209 + i.val, by omega⟩) ++
        (List.ofFn (fun i : Fin 32 => onlineInit slot salt ⟨217 + i.val, by omega⟩) ++
          [onlineInit slot salt ⟨249, by decide⟩])) = _
  rw [tag, phase, funext slotBytes, funext saltBytes]

theorem online_core_zero (slot : Fin 8 → UInt8) (salt : Fin 32 → UInt8)
    (i : Fin 200) : onlineInit slot salt ⟨i.val, by omega⟩ = 0 := by
  change onlineInit slot salt (i.castLE (by decide : 200 ≤ 345)) = 0
  have bound : i.val < 200 := i.isLt
  have count : ¬ i.val = 200 := by omega
  have tags : ¬ (i.val = 208 ∨ i.val = 249) := by omega
  have notSlot : ¬ (209 ≤ i.val ∧ i.val < 217) := by omega
  have notSalt : ¬ (217 ≤ i.val ∧ i.val < 249) := by omega
  have cursor : ¬ i.val = 344 := by omega
  simp only [onlineInit, Fin.val_castLE, ite_eq_right count, ite_eq_right tags,
    dite_eq_right notSlot, dite_eq_right notSalt, ite_eq_right cursor]


/-- LLVM packs one vector comparison bit per lane before comparing the
word with an all-ones constant. -/
def linkedEqualityMask {α : Type} [DecidableEq α] {n : Nat}
    (stored supplied : Fin n → α) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (stored i = supplied i)))).cast List.length_ofFn

theorem linked_equality_mask_bit {α : Type} [DecidableEq α] {n : Nat}
    (stored supplied : Fin n → α) (i : Fin n) :
    (linkedEqualityMask stored supplied).getLsbD i.val = decide (stored i = supplied i) := by
  rw [linkedEqualityMask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem linked_equality_mask_exact {α : Type} [DecidableEq α] {n : Nat}
    (stored supplied : Fin n → α) :
    linkedEqualityMask stored supplied = BitVec.allOnes n ↔ stored = supplied := by
  constructor
  · intro all
    funext i
    have same := congrArg (fun mask : BitVec n => mask.getLsbD i.val) all
    rw [linked_equality_mask_bit, BitVec.getLsbD_allOnes, decide_eq_true i.isLt] at same
    exact of_decide_eq_true same
  · intro same
    subst supplied
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    exact (linked_equality_mask_bit stored stored ⟨i, inside⟩).trans (by
      rw [BitVec.getLsbD_allOnes, decide_eq_true inside]
      simp)

structure RegistryBinding where
  slot : Nat
  salt : Fin 32 → UInt8

def linkedRegistryGuard {n : Nat} (entries : Fin n → Option RegistryBinding)
    (index : Nat) (salt : Fin 32 → UInt8) : Bool :=
  if inside : index < n then
    match entries ⟨index, inside⟩ with
    | none => false
    | some job => decide (job.slot = index ∧ linkedEqualityMask job.salt salt = BitVec.allOnes 32)
  else false

/-- The four gates checked in linked LLVM permit verification exactly
for a present record at the requested slot with the supplied salt. -/
theorem linked_registry_guard_exact {n : Nat} (entries : Fin n → Option RegistryBinding)
    (index : Nat) (salt : Fin 32 → UInt8) :
    linkedRegistryGuard entries index salt = true ↔
      ∃ (inside : index < n) (job : RegistryBinding), entries ⟨index, inside⟩ = some job ∧
        job.slot = index ∧ job.salt = salt := by
  unfold linkedRegistryGuard
  by_cases inside : index < n
  · rw [dite_eq_left inside]
    cases selected : entries ⟨index, inside⟩ with
    | none => simp [inside, selected]
    | some job =>
      simp [inside, selected]
      intro _
      exact linked_equality_mask_exact job.salt salt
  · simp [inside]

/-- The linked typed verifier scans the output words and then the prefix
bytes, returning on the first unequal element. -/
def linkedSequentialEqual {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], [] => true
  | a :: stored, b :: supplied => decide (a = b) && linkedSequentialEqual stored supplied
  | _, _ => false

theorem linked_sequential_equal_exact {α : Type} [DecidableEq α] (a b : List α) :
    linkedSequentialEqual a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [linkedSequentialEqual]
  | cons first rest ih => cases b <;> simp [linkedSequentialEqual, ih]

def linkedTypedEnvelope {Word Byte : Type} [DecidableEq Word] [DecidableEq Byte]
    (expected supplied : List Word) (saved submitted : List Byte) : Bool :=
  decide (submitted.length = saved.length) &&
    linkedSequentialEqual expected supplied && linkedSequentialEqual saved submitted

theorem linked_typed_envelope_exact {Word Byte : Type} [DecidableEq Word] [DecidableEq Byte]
    (expected supplied : List Word) (saved submitted : List Byte) :
    linkedTypedEnvelope expected supplied saved submitted = true ↔
      expected = supplied ∧ saved = submitted := by
  simp only [linkedTypedEnvelope, Bool.and_eq_true, decide_eq_true_eq, linked_sequential_equal_exact]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun ⟨words, bytes⟩ => ⟨⟨by rw [bytes], words⟩, bytes⟩⟩

#print axioms initialize_exact
#print axioms clone_exact
#print axioms final_block_exact
#print axioms linked_finalizer_mix_exact
end VerifierShakeAbsorberMemory

#print axioms VerifierShakeAbsorberMemory.online_init_fields
#print axioms VerifierShakeAbsorberMemory.online_clone_exact

#print axioms VerifierShakeAbsorberMemory.online_pending_bytes_exact
#print axioms VerifierShakeAbsorberMemory.online_core_zero

#print axioms VerifierShakeAbsorberMemory.linked_equality_mask_exact
#print axioms VerifierShakeAbsorberMemory.linked_registry_guard_exact

#print axioms VerifierShakeAbsorberMemory.linked_typed_envelope_exact
