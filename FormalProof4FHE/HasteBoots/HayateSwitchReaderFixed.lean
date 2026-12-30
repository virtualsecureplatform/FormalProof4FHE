module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderCalls

@[expose] public section
/-! Fixed byte arrays have no count prefix. A complete word is
passed through the extracted constructor without changing its bits.
The digest is the full 64-byte array in its original order. -/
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

theorem digest_eq (bs : Octets) :
    digest bs = some (NativeByteCodec.digest.read bs) := by
  let p := Code.readerDigest
  let m := Code.before vm p 0 [blob bs] ()
  have h : Code.invoke vm p 1 [blob bs] () = Code.resume 6 2 (some (split 64 bs,m)) := rfl
  rw [digest,execute,Code.evaluate,Code.eval,show 5 = 1+4 from rfl,Code.invoke_add,h,
    split,NativeByteCodec.digest,NativeByteCodec.fixed]
  by_cases ok : 64 ≤ bs.length
  · have len : (bs.take 64).length = 64 := by simp [ok]
    rw [ite_eq_left ok]
    dsimp only
    rw [dite_eq_left len]
    let v : V := .pair (blob (bs.take 64)) .empty
    change (readDigest v).bind (fun x => some (some (x,bs.drop 64))) = _
    have eq : readDigest v = some (fun i : Fin 64 =>
        (bs.take 64)[i.val]'(by rw [len]; exact i.isLt)) := by
      change (if h : (bs.take 64).length = 64 then
        some (fun i : Fin 64 => (bs.take 64)[i.val]'(by rw [h]; exact i.isLt)) else none) = _
      rw [dite_eq_left len]
    rw [eq]
    rfl
  · have bad : (bs.take 64).length ≠ 64 := by simp [ok]
    rw [ite_eq_right ok]
    dsimp only
    rw [dite_eq_right bad]
    rfl

theorem word_eq (bs : Octets) :
    word bs = some (WhirProofBytes.word.read bs) := by
  let p := Code.readerWord
  let m := Code.before vm p 0 [blob bs] ()
  have h : Code.invoke vm p 1 [blob bs] () = Code.resume 6 2 (some (split 8 bs,m)) := rfl
  rw [word,execute,Code.evaluate,Code.eval,show 6 = 1+5 from rfl,Code.invoke_add,h,
    split,WhirProofBytes.word]
  by_cases ok : 8 ≤ bs.length
  · rw [ite_eq_left ok]
    have len : (bs.take 8).length = 8 := by simp [ok]
    let u := (m.write 6 (.present (.pair (blob (bs.take 8)) (blob (bs.drop 8))))).slots
    let e : Frame := ⟨2,[],()⟩
    let k := e.before vm p u 2
    have step : vm.run p (e.start u) 3 = Code.resume 14 9
        ((integer 8 (bs.take 8)).map (·,k)) := rfl
    have seed : Code.resume 6 2
        (some (.present (.pair (blob (bs.take 8)) (blob (bs.drop 8))),m)) = e.start u := rfl
    rw [seed,show 5 = 3+2 from rfl,Machine.run_add,step,integer,ite_eq_left len]
    change some (some (Words.word (Words.make (fromLittleEndian (bs.take 8))),bs.drop 8)) =
      some ((NativeIndexInputView.readU64 (bs.take 8)).map (fun x => (x,bs.drop 8)))
    rw [Words.make_eq,NativeIndexInputView.readU64,dite_eq_left len,Option.map_some]
    congr 3
    exact Words.word_val ⟨fromLittleEndian (bs.take 8),by
      have b := TranscriptFrame.fromLittleEndian_lt (bs.take 8)
      rw [len] at b
      exact b⟩
  · have bad : (bs.take 8).length ≠ 8 := by simp [ok]
    rw [ite_eq_right ok]
    dsimp only
    rw [NativeIndexInputView.readU64,dite_eq_right bad]
    rfl

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
