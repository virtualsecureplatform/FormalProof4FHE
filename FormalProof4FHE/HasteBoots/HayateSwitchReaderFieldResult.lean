module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderFieldStep

@[expose] public section
/-! Agreement with the structural fixed-vector codec, for arbitrary
inputs and all length encodings. A wrong length can be rejected early. -/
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

open NativePrefixCodec (usize readCount)
open Arithmetic.Coeff (raw)

namespace Field

def output (xs : List GoldWord) (n : ℕ) (bs : Octets) : ReplyOf Sextic :=
  (readCount WhirProofBytes.word n bs).map fun r => (raw (xs ++ r.1),r.2)

theorem loop (xs : List GoldWord) (n : ℕ) (bs : Octets) (len : xs.length + n = 6) :
    Done (head xs bs) (7*n+4) (post readScalar (output xs n bs)) := by
  induction n generalizing xs bs with
  | zero =>
    simp only [output,readCount,Option.map_some,List.append_nil]
    exact (result xs bs len).after (leave xs bs len) (by decide)
  | succ i ih =>
    have lt : xs.length < 6 := by omega
    have h := (advance xs bs lt).trans (call xs bs)
    cases step : WhirProofBytes.word.read bs with
    | none =>
      rw [step] at h
      rw [output,readCount,step]
      exact (failed xs).after h (by omega)
    | some r =>
      obtain ⟨x,t⟩ := r
      rw [step] at h
      have k := (h.trans (bounds xs x t lt)).trans (save xs x t lt)
      have e : output xs (i+1) bs = output (xs ++ [x]) i t := by
        simp only [output,readCount,step,Option.bind_some,Option.map_map,
          Function.comp_def,List.append_assoc,List.singleton_append]
      rw [e]
      exact (ih (xs ++ [x]) t (by simp; omega)).after k (by omega)

theorem decoded (bs : Octets) :
    field bs = some ((usize.read bs).bind fun r =>
      if r.1.val = 6 then output [] 6 r.2 else none) := by
  cases h : usize.read bs with
  | none => exact total (n := 1) (k := 52) (miss h) (rejected.weaken (by decide))
  | some r =>
    obtain ⟨n,t⟩ := r
    rw [Option.bind_some]
    by_cases ok : n.val = 6
    · rw [ite_eq_left ok]
      have first := enter h
      rw [ok] at first
      exact total (n := 1) (k := 52) first ((loop [] 6 t rfl).after (start t) (by decide))
    · rw [ite_eq_right ok]
      exact total (n := 1) (k := 52) (enter h) ((wrong n.val t ok).weaken (by decide))

end Field

theorem field_eq (bs : Octets) : field bs = some (Rust.scalar.read bs) := by
  rw [Field.decoded]
  dsimp only [Rust.scalar,NativePrefixCodec.fixed,NativePrefixCodec.vector]
  cases e : usize.read bs with
  | none => rfl
  | some r =>
    obtain ⟨n,t⟩ := r
    dsimp only [Option.bind_some,Field.output]
    have q : (if n.val = 6 then (readCount WhirProofBytes.word 6 t).map
        (fun r => (raw ([] ++ r.1),r.2)) else none) =
        (if n.val = 6 then (readCount WhirProofBytes.word n.val t).map
        (fun r => (raw ([] ++ r.1),r.2)) else none) := by
      split
      · next h => rw [h]
      · rfl
    rw [q]
    cases h : readCount WhirProofBytes.word n.val t with
    | none => split <;> rfl
    | some w =>
      obtain ⟨xs,s⟩ := w
      have len := count_length _ h
      have small : xs.length < 2^64 := len ▸ n.isLt
      rw [Option.bind_some,dite_eq_left small,Option.bind_some]
      dsimp only
      by_cases ok : n.val = 6
      · have he := len.trans ok
        rw [ite_eq_left ok,dite_eq_left he,Option.map_some,List.nil_append]
        congr 3
        funext i
        rw [raw,List.getElem?_eq_getElem (by rw [he]; exact i.isLt)]
        rfl
      · rw [ite_eq_right ok,dite_eq_right (mt len.symm.trans ok)]

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
