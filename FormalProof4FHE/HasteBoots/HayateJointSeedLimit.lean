module
public import FormalProof4FHE.HasteBoots.HayateJointVecDirectory

@[expose] public section
/-! Bound the real claims payload, including vector length
prefixes, and derive validity of both additional transcript frames.
Only the earlier child frames must be supplied by the parent verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open WhirTableSlots (Tables)
open HayatePayload (Stream)
open Verifier (P Sent)
variable {t cap dense : ℕ}

open NativePrefixCodec (Codec vector)
open TranscriptFrame (Valid lengthLimit)
variable {d : Pending t w} {pf : Proof}

theorem vector_size {X : Type} (codec : Codec X) (xs : Vec X) (n : ℕ)
    (h : ∀ x, (codec.encode x).length ≤ n) :
    ((vector codec).encode xs).length ≤ 9 + xs.val.length * n := by
  have le (ys : List X) : (ys.flatMap codec.encode).length ≤ ys.length * n := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (h y)
  simp only [NativePrefixCodec.vector,List.length_append]
  exact Nat.add_le_add (NativeUsizeMessage.encode_length _) (le xs.val)

theorem scalars (xs : Vec Sextic) :
    ((vector HayateMessageBytes.extension).encode xs).length ≤ 9 + xs.val.length * 49 :=
  vector_size _ _ _ fun x => (HayateMessageBytes.length x).le

theorem indices (xs : TableIndex) :
    ((vector WhirProofBytes.index).encode xs).length ≤ 9 + xs.val.length * 9 :=
  vector_size _ _ _ fun _ => NativeUsizeMessage.encode_length _

namespace Dimensions

variable (h : Dimensions d pf cap)

include h in
theorem table_count : t ≤ w.val+1 := by
  have le := sum_le_sum (s := univ) fun j _ =>
    (show 1 ≤ d.counts j from (h.checks.sizes j).1)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,d.total] using le

theorem size {tail : Route q} (ok : preflight i tail h.claim pf.authentication) :
    (Seed.payload.encode (payload d pf)).length ≤ 2^18 := by
  have hd := vector_size NativeByteCodec.digest pf.directory.trees 64 (fun x => by
    rw [NativeByteCodec.digest_encode,List.length_ofFn])
  have hs := indices pf.directory.slots
  have hc := indices pf.directory.sizes
  have ht := scalars pf.targets
  have hx := scalars d.point
  have point : d.point.val.length = (stage i).K.log2 := ok.2.1
  have small : (stage i).K.log2 ≤ 18 := by
    exact (show ∀ j : Fin 6, (stage j).K.log2 ≤ 18 by decide +kernel) i
  have num := h.table_count
  have targets := h.targets.trans d.total
  rw [h.trees] at hd
  rw [h.slots] at hs
  rw [h.sizes] at hc
  simp only [Seed.payload,payload,NativePrefixCodec.product,List.length_append]
  omega

theorem frames {tail : Route q} (ok : preflight i tail h.claim pf.authentication)
    (pre : ∀ f ∈ d.pre, TranscriptFrame.Valid f) :
    ∀ f ∈ Seed.stream d.pre (payload d pf), TranscriptFrame.Valid f := by
  intro f mem
  rcases List.mem_append.mp mem with m|m
  · exact pre f m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨by change (NativeTranscript.utf8 Seed.claimsLabel).length < lengthLimit; decide +kernel,
      (h.size ok).trans_lt (by decide)⟩
  unfold TranscriptFrame.Valid
  decide +kernel

end Dimensions
end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
