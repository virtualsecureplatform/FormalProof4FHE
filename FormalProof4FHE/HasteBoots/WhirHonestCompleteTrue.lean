module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteInputs

@[expose] public section
/-! Completeness for two input ciphertexts with the output computed by canonical PBS. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteTrue
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirPbsRows (Ciphertext)
open WhirHonestLayout (standalone)
open WhirHonestCompleteBinding (Space Envelope attachHeader)
open WhirHonestCompletePacket (ready proof)
open WhirHonestStageInputs (Prover)
open WhirHonestBranches (br ks)
open WhirFixedAssignment (compiled)
open WhirHonestHeader (Header)
open WhirOtp (Memory)
open WhirPbsHonest (Wiring)
open WhirHonestCompleteInputs (fixed design triple correct Inputs prepared)
open WhirHonestCompleteDirect (bits difficulty)
open WhirHonestCompleteChecked (Prefix)
open WhirGoldFour (K)
noncomputable section

variable (p : Plan) (x y : Ciphertext p.params.header.setup.config.lwe.val)
  (a : Memory) (wiring : Digest → Wiring p.base.m p.params.header.setup.config.n.val)

variable (s : Space (design p x y a wiring) (triple p x y)) (e : Envelope (design p x y a wiring) (triple p x y)) (h : Header)
variable (b : Prover (compiled (fixed p x y a wiring s)).br (compiled (fixed p x y a wiring s)).rl)
  (d : Prover (compiled (fixed p x y a wiring s)).ks (compiled (fixed p x y a wiring s)).rr) (v : ℕ → K)


structure Range (q : Plan) : Prop where
  min : 9 ≤ q.base.fuel
  max : q.base.fuel ≤ 64
  dim : q.base.k ≤ 2^32

theorem valid (w : World) (ok : Inputs (fixed p x y a wiring s) b d (attachHeader (design p x y a wiring) (triple p x y) e h) w) :
    ready (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) w :=
  prepared (fixed p x y a wiring s) b d _ w (correct p x y) ok

theorem direct (r : Range p)
    (inputs : ∀ w, Inputs (fixed p x y a wiring s) b d (attachHeader (design p x y a wiring) (triple p x y) e h) w) :
    law {w | ¬ WhirHonestCompleteDirect.passes (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) v w} ≤ 1 / 2^128 :=
  WhirHonestCompleteDirect.completeness (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) v WhirHonestParent.early r.min
    (WhirHonestCompleteLimit.range p.base (bits p) (difficulty p) r.max r.dim)
    (fun w => valid p x y a wiring s e h b d w (inputs w))

theorem checked (send : World → WhirForkVerifier.Wire p.base.k → WhirHonestStreamDesign.Request)
    (r : Range p) (inputs : ∀ w, Inputs (fixed p x y a wiring s) b d (attachHeader (design p x y a wiring) (triple p x y) e h) w)
    (pre : ∀ w f, proof (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) v w = some f →
      Prefix (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) send w f) :
    law {w | ¬ WhirHonestCompleteChecked.passes (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) v send w} ≤ 1 / 2^128 :=
  WhirHonestCompleteChecked.completeness (design p x y a wiring) (triple p x y) s e h standalone a (br (fixed p x y a wiring s) b) (ks (fixed p x y a wiring s) d) v send WhirHonestParent.early
    r.min ((WhirHonestCompleteLimit.range p.base (bits p) (difficulty p) r.max r.dim).trans
      (by decide)) (fun w => valid p x y a wiring s e h b d w (inputs w)) pre

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteTrue
