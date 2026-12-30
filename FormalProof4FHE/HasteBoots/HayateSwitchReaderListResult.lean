module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderListStep

@[expose] public section
/-! The loop accumulates a prefix of the structural vector.
The fuel bound depends only on the target usize width, including when
a malformed prefix declares the maximum length. -/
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

open NativePrefixCodec (usize Codec Vector readCount)
variable (k : Kind) {a : Item X} {c : Codec X}

namespace Lists

def output (c : Codec X) (xs : List X) (i : ℕ) (bs : Octets) : ReplyOf (Vector X) :=
  (readCount c i bs).bind fun r => complete (xs ++ r.1) r.2

theorem loop (ok : Agrees a c) (xs : List X) (i : ℕ) (n : Usize) (bs : Octets)
    (len : xs.length + i = n.val) :
    Done k a (head a xs n.val bs) (8*i+3) (post (readVec a.get) (output c xs i bs)) := by
  induction i generalizing xs bs with
  | zero =>
    simp only [output,readCount,Option.bind_some,List.append_nil]
    exact (result k a ok xs bs (by rw [show xs.length = n.val from len]; exact n.isLt)).after
      (leave k a xs n.val bs len) (by decide)
  | succ i ih =>
    have lt : xs.length < n.val := by omega
    have h := (advance k a xs n.val bs lt).trans (call k a ok xs n.val bs)
    cases step : c.read bs with
    | none =>
      rw [step] at h
      rw [output,readCount,step]
      exact (failed k a xs n.val).after h (by omega)
    | some r =>
      obtain ⟨x,t⟩ := r
      rw [step] at h
      have w := (h.trans (prepare k a xs n.val x t)).trans (save k a xs n.val x t)
      have e : output c xs (i+1) bs = output c (xs ++ [x]) i t := by
        rw [output,output,readCount,step,Option.bind_some]
        cases readCount c i t with
        | none => rfl
        | some z => simp only [Option.map_some,Option.bind_some,List.append_assoc,
            List.singleton_append]
      rw [e]
      exact (ih (xs ++ [x]) t (by simp; omega)).after w (by omega)

theorem codec (c : Codec X) (bs : Octets) :
    (NativePrefixCodec.vector c).read bs =
      (usize.read bs).bind (fun r => output c [] r.1.val r.2) := by
  dsimp only [NativePrefixCodec.vector,output,List.nil_append,complete,checked]
  congr 1
  funext r
  cases readCount c r.1.val r.2 with
  | none => rfl
  | some z =>
    dsimp only [Option.bind_some]
    split <;> rfl

end Lists

attribute [local irreducible] execute

theorem vector_eq (ok : Agrees a c) (bs : Octets) :
    (vector k a).run bs = some ((NativePrefixCodec.vector c).read bs) := by
  dsimp only [vector]
  rw [show 8*2^64+9 = 1+(8*2^64+8) by decide,Lists.codec]
  cases e : usize.read bs with
  | none =>
    exact total (get := readVec a.get) (n := 1) (k := 8*2^64+8) (Lists.miss k a e)
      ((Lists.rejected k a).weaken (by decide))
  | some p =>
    obtain ⟨n,t⟩ := p
    rw [Option.bind_some]
    have bound := n.isLt
    exact total (get := readVec a.get) (n := 1) (k := 8*2^64+8) (Lists.enter k a e)
      ((Lists.loop k ok [] n.val n t (Nat.zero_add _)).after (Lists.start k a n.val t) (by omega))

theorem vector_agrees (ok : Agrees a c) :
    Agrees (vector k a) (NativePrefixCodec.vector c) :=
  ⟨roundtrip ok.inverse,vector_eq k ok⟩

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
