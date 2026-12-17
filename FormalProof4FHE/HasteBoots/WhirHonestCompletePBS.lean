module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteFinal
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteTrue
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSize

@[expose] public section
/-! Completeness for a canonical PBS output with both ciphertexts fixed before the oracle is sampled. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePBS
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
open WhirHonestCompleteCollect (sampled)
open WhirHonestCompletePacket (parent)
open WhirHonestCompleteFinal (Honest)
open WhirHonestCompleteJoint (Range)
open WhirHonestStreamDesign (Request)
open OracleProgram (Program)
noncomputable section

variable (p : Plan) (x y : Ciphertext p.params.header.setup.config.lwe.val)
  (a : Memory) (wiring : Digest → Wiring p.base.m p.params.header.setup.config.n.val)

variable (s : Space (design p x y a wiring) (triple p x y)) (e : Envelope (design p x y a wiring) (triple p x y)) (h : Header)
variable (b : Prover (compiled (fixed p x y a wiring s)).br (compiled (fixed p x y a wiring s)).rl)
  (d : Prover (compiled (fixed p x y a wiring s)).ks (compiled (fixed p x y a wiring s)).rr) (v : ℕ → K)


variable {A B : Type} (left : Program A) (right : Program B)
  (send : World → WhirForkVerifier.Wire p.base.k → Request)
  (r : Request) (ok : r.table.ready = true)

local notation "P" => design p x y a wiring
local notation "T" => triple p x y
local notation "L" => br (fixed p x y a wiring s) b
local notation "R" => ks (fixed p x y a wiring s) d

theorem completeness (range : Range P r ok standalone)
    (inputs : ∀ w, sampled r ok w → Inputs (fixed p x y a wiring s) b d (attachHeader P T e h) w)
    (honest : ∀ w, sampled r ok w → ∀ f, proof P T s e h standalone a L R v w = some f →
      Honest P T s left right r ok (send w f) w (parent P T s e h standalone a L R w) f) :
    law {w | ¬ WhirHonestCompleteChecked.passes P T s e h standalone a L R v send w} ≤ 1 / 2^128 :=
  WhirHonestCompleteFinal.completeness P T s e h standalone a L R v send left right r ok range
    (fun w hit => WhirHonestCompleteTrue.valid p x y a wiring s e h b d w (inputs w hit)) honest

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePBS
