module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderWidths

@[expose] public section
/-! The count returned by the release reader agrees on every
input with the structural prefix codec, including both invalid tags
and all shorter-than-advertised buffers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Reader
open InputIndexedOracle (Byte)
open InputIndexedOracle renaming Input → Octets
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open TranscriptFrame (fromLittleEndian)
open Wire (Sextic)
open Wire.Replay
open Source.Code (Entry Path Total)

open NativeIntegerPrefix (readCountPrefix64)

theorem reject (tag : Byte) (bs : Octets) (bad : tag = 254 ∨ tag = 255) :
    count (tag::bs) = some none := by
  have lt : ¬tag.val < 251 := by rcases bad with rfl|rfl <;> decide
  have h := count_branch tag bs
  rw [decide_eq_false lt,ite_eq_right (by decide)] at h
  obtain ⟨b,e⟩ := Entry.restart h
  rw [count,execute,Code.evaluate,Code.eval,show 17 = 4+(3+10) from rfl,Code.invoke_add,e,
    Machine.run_add]
  have done : vm.run p ((path tag bs 9).start b) 3 = .returned .absent () := by
    rcases bad with rfl|rfl <;> rfl
  rw [done,Machine.returned]
  rfl

attribute [local irreducible] count

set_option maxHeartbeats 330000

theorem refCount (bs : Octets) : count bs = some (readCountPrefix64 bs) := by
  cases bs with
  | nil => exact empty
  | cons tag bs =>
    by_cases lt : tag.val < 251
    · rw [short tag bs lt,readCountPrefix64,ite_eq_left lt]
    have h : tag = 251 ∨ tag = 252 ∨ tag = 253 ∨ tag = 254 ∨ tag = 255 := by
      have r := tag.isLt
      simp only [Fin.ext_iff]
      change tag.val = 251 ∨ tag.val = 252 ∨ tag.val = 253 ∨ tag.val = 254 ∨ tag.val = 255
      omega
    rcases h with rfl|rfl|rfl|rfl|rfl
    · rw [width2,readCountPrefix64,ite_eq_right lt,ite_eq_left rfl]
      simp [takeCount]
      split_ifs <;> first | rfl | omega
    · rw [width4,readCountPrefix64,ite_eq_right lt]
      simp [takeCount,show (252 : Byte) ≠ 251 by decide]
      split_ifs <;> first | rfl | omega
    · rw [width8,readCountPrefix64,ite_eq_right lt]
      simp [takeCount,show (253 : Byte) ≠ 251 by decide,show (253 : Byte) ≠ 252 by decide]
      split_ifs <;> first | rfl | omega
    · rw [reject _ _ (Or.inl rfl)]
      rfl
    · rw [reject _ _ (Or.inr rfl)]
      rfl

theorem fits {bs rest : Octets} {n : ℕ} (ok : readCountPrefix64 bs = some (n,rest)) :
    n < 2^64 := by
  cases bs with
  | nil => cases ok
  | cons tag tail =>
    rw [readCountPrefix64] at ok
    split at ok
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact tag.isLt.trans_le (by decide)
    · let w := if tag = 251 then 2 else if tag = 252 then 4 else if tag = 253 then 8 else 0
      change (if w = 0 ∨ tail.length < w then none else
        some (fromLittleEndian (tail.take w),tail.drop w)) = _ at ok
      by_cases short : w = 0 ∨ tail.length < w
      · rw [ite_eq_left short] at ok
        cases ok
      rw [ite_eq_right short] at ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      apply lt_of_lt_of_le (TranscriptFrame.fromLittleEndian_lt _)
      apply le_trans _ (show 256^8 ≤ (2:ℕ)^64 by decide)
      apply Nat.pow_le_pow_right (by decide)
      rw [List.length_take]
      unfold w
      split_ifs <;> omega

theorem count_eq (bs : Octets) :
    count bs = some ((NativePrefixCodec.usize.read bs).map fun r => (r.1.val,r.2)) := by
  rw [refCount,NativePrefixCodec.usize_read_eq_count_prefix64]
  cases h : readCountPrefix64 bs with
  | none => rfl
  | some r =>
    obtain ⟨n,t⟩ := r
    rw [Option.bind_some,dite_eq_left (fits h)]
    rfl

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
