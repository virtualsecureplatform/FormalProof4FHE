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

#print axioms initialize_exact
#print axioms clone_exact
end VerifierShakeAbsorberMemory
