module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGates
import all Init.Data.String.Defs

@[expose] public section
/-! Length bounds for the trusted setup and the canonical public statement. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeFrame
open InputIndexedOracle NativeTranscript
open NativePrefixCodec (Codec usize product transport)
open NativeGoldPbsSetupWire (Setup bitsCodec setupCodec rootsCodec)
open NativeRootMessage (Digest)
open WhirHonestDecoderWire (Header Roots Words Sources frame fixed codec)
open WhirHonestDecoderClaim (Triple encode)
open TranscriptFrame (Valid lengthLimit)
noncomputable section

private theorem vector {A : Type} (c : Codec A) (k : ℕ)
    (h : ∀ a, (c.encode a).length = k) (v : NativePrefixCodec.Vector A) :
    ((NativePrefixCodec.vector c).encode v).length ≤ 9 + v.val.length*k := by
  have eq (l : List A) : (l.flatMap c.encode).length = l.length*k := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simp only [NativePrefixCodec.vector,List.length_append,eq]
  exact Nat.add_le_add_right (NativeUsizeMessage.encode_length _) _

theorem roots (v : Roots) : (rootsCodec.encode v).length ≤ 9 + v.val.length*64 :=
  vector NativeByteCodec.digest 64 (fun _ => List.length_ofFn) v

theorem words (v : Words) :
    (WhirHonestDecoderWire.wordsCodec.encode v).length ≤ 9 + v.val.length*8 :=
  vector WhirProofBytes.word 8 WhirMultiProof.raw_len v

private theorem dig (d : Digest) : (NativeByteCodec.digest.encode d).length = 64 :=
  List.length_ofFn

open NativeGoldPbsSetupWire in
theorem setup (x : Setup) (l : x.br.roots.val.length = 16) (r : x.ks.roots.val.length = 13) :
    (setupCodec.encode x).length ≤ 2200 := by
  simp only [setupCodec,setupFields,binaryCodec,binaryFields,configCodec,configFields,
    keyCodec,keyFields,switchingCodec,switchingFields,product,transport,Equiv.symm_symm,
    bitsCodec,List.length_append,dig]
  have b := roots x.br.roots
  have k := roots x.ks.roots
  rw [l] at b
  rw [r] at k
  let f (v : NativeUsizeMessage.Usize) : (usize.encode v).length ≤ 9 :=
    NativeUsizeMessage.encode_length v
  refine le_trans (Nat.add_le_add
    (Nat.add_le_add (f _) (Nat.add_le_add (f _) (Nat.add_le_add (f _)
      (Nat.add_le_add (f _) (Nat.add_le_add (f _) (f _))))))
    (Nat.add_le_add (Nat.add_le_add b (Nat.add_le_add (Nat.le_refl 64)
      (Nat.add_le_add (f _) (Nat.add_le_add (f _) (f _)))))
      (Nat.add_le_add (Nat.add_le_add (f _) (Nat.add_le_add (f _) (Nat.add_le_add (f _) (f _))))
        (Nat.add_le_add (Nat.le_refl 64) k)))) (by decide)

theorem prior (h : Header) (l : h.setup.br.roots.val.length = 16)
    (r : h.setup.ks.roots.val.length = 13) : (fixed h).length ≤ 3400 := by
  have a := roots h.contexts
  rw [h.count] at a
  simp only [fixed,List.length_append,bitsCodec,usize]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (NativeUsizeMessage.encode_length _)
    (NativeUsizeMessage.encode_length _)) (setup _ l r)) a).trans (by decide)

theorem statement {d : ℕ} (hd : d < 2^64) (t : Triple d) (dim : d = 728) :
    (WhirHonestDecoderWire.statementCodec.encode (encode hd t)).length ≤ 18000 := by
  have mask (v : WhirPbsRows.Ciphertext d) :
      (WhirHonestDecoderWire.wordsCodec.encode (WhirHonestDecoderClaim.mask hd v)).length ≤
        9 + 728*8 := by
    have h := words (WhirHonestDecoderClaim.mask hd v)
    simpa only [WhirHonestDecoderClaim.mask,List.length_ofFn,dim] using h
  simp only [WhirHonestDecoderWire.statementCodec,encode,NativeGoldPbsSetupWire.statementFields,
    transport,product,Equiv.symm_symm,List.length_append]
  have raw (x : NativeFieldRepresentation.GoldWord) : (WhirProofBytes.word.encode x).length ≤ 8 :=
    (WhirMultiProof.raw_len x).le
  exact (Nat.add_le_add (mask _) (Nat.add_le_add (raw _) (Nat.add_le_add (mask _)
    (Nat.add_le_add (raw _) (Nat.add_le_add (mask _) (raw _)))))).trans (by decide)

theorem valid (h : Header) (l : h.setup.br.roots.val.length = 16)
    (r : h.setup.ks.roots.val.length = 13) (dim : h.setup.config.lwe.val = 728)
    (t : Triple h.setup.config.lwe.val) (v : Sources)
    (a : v.1.val.length = 17) (b : v.2.1.val.length = 2) (c : v.2.2.1.val.length = 4)
    (d : v.2.2.2.val.length = 2048) :
    Valid (frame h (encode h.setup.config.lwe.isLt t,v)) := by
  have w := roots v.1
  have x := roots v.2.1
  have y := roots v.2.2.1
  have z := words v.2.2.2
  rw [a] at w
  rw [b] at x
  rw [c] at y
  rw [d] at z
  refine ⟨?_,?_⟩
  · change WhirHonestDecoderWire.domain.length < lengthLimit
    decide
  · simp only [frame,codec,product,List.length_append]
    exact lt_of_le_of_lt (Nat.add_le_add (prior h l r)
      (Nat.add_le_add (statement _ t dim)
        (Nat.add_le_add w (Nat.add_le_add x (Nat.add_le_add y z))))) (by decide)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeFrame
