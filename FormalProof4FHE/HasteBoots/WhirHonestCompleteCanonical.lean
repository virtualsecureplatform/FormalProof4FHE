module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteAssembly

@[expose] public section
/-! Capped completeness for a finite seed table, honest physical encodings and the canonical PBS output. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteCanonical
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
open WhirHonestCompleteAssembly (Submitted honest)
open WhirHonestCompleteCollect (base)
open WhirHonestCompleteSize (Limits config calibrated)
open WhirHonestCompleteJoint (calls)
open WhirHonestQueryInputs (plans)
open WhirHonestGateCover (capacity)
open WhirHonestPackageRun (InputPlan)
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

variable {ι : Type} [Fintype ι]
  (items : ι → InputPlan (WhirHonestQueryInputs.fixed (base r ok))) (route : Digest → ι)

theorem completeness (limits : Limits r ok)
    (fuel : (config r ok).fuel = p.base.fuel) (min : 9 ≤ p.base.fuel)
    (dim : p.base.k ≤ 2^32) (same : plans (base r ok) = items ∘ route)
    (small : calls r ok * capacity (WhirHonestQueryInputs.fixed (base r ok)) items ≤ 2^127)
    (inputs : ∀ w, sampled r ok w → Inputs (fixed p x y a wiring s) b d (attachHeader P T e h) w)
    (written : ∀ w, sampled r ok w → ∀ f, proof P T s e h standalone a L R v w = some f →
      ∃ ready : (send w f).table.ready = true,
        Submitted (send w f) ready w (parent P T s e h standalone a L R w) P T s left right r ok f) :
    law {w | ¬ WhirHonestCompleteChecked.passes P T s e h standalone a L R v send w} ≤ 1 / 2^128 := by
  refine WhirHonestCompletePBS.completeness p x y a wiring s e h b d v left right send r ok
    (calibrated r ok items route P limits fuel min dim same small) inputs ?_
  intro w hit f gen
  obtain ⟨ready,data⟩ := written w hit f gen
  exact honest _ ready _ _ _ _ _ _ _ _ _ _ data

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteCanonical
