import Lean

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
      simp [endByte] <;> decide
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

#print axioms initialize_exact
#print axioms clone_exact
#print axioms final_block_exact
#print axioms linked_finalizer_mix_exact
end VerifierShakeAbsorberMemory
