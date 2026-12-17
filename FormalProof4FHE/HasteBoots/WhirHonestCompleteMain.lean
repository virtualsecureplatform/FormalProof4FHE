module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteChain

@[expose] public section
/-! Assemble a main WHIR wire from the four mined rounds and verify it end to end. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteMain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Readers schedule initial)
open WhirMainStages (opening)
open WhirHonestCompleteColumns (Data)
open WhirHonestCompleteHead (Source packet draw key nextState)
open WhirHonestCompleteChain (Generated root1 tail accepted)
open WhirHonestCompleteSegment (Ready)
open WhirHonestShift (claimed)
open WhirHonestStage (Result)
open WhirHonestPrepare (success)
open WhirMultiProof (Quartic extValue)
noncomputable section

structure Trace where
  x : Result 1
  batch : Input × K
  y : Result 4
  z : Result 4
  final : WhirHonestExecute.Result 3
  nonce : WhirJointQueries.Nonce

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (w : World) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K) (tr : Trace)

abbrev edge := (schedule pr grind base).first
abbrev state := nextState (edge pr grind base) w ctx pr spec msg G src tr.x
abbrev row := claimed a tr.x.out

def wire (otp : Quartic) (veil : Fin 228 → Quartic) :=
  packet w ctx pr spec msg G src tr.x otp veil
    (tail pr grind base ctx w (row a tr) tr.y tr.z tr.final tr.nonce)

structure Built : Prop where
  first : Ready (edge pr grind base) w 0 fuel (initial (opening spec msg pr)) a msg.out.second.1
    (fun b => root1 pr grind base ctx w b) tr.x
  batch : answer (draw pr fuel spec msg tr.x) w = some tr.batch
  later : Generated pr grind base ctx fuel w (state pr grind base w ctx spec msg G src tr)
    (row a tr) tr.batch.1 tr.y tr.z tr.final tr.nonce

theorem size :
    (state pr grind base w ctx spec msg G src tr).size = 2^17 :=
  (WhirHonestWeights.length 1 tr.x.stage.checks tr.x.out.trace (initial (opening spec msg pr))).trans
    (show (2^18 : ℕ) / 2^1 = 2^17 by decide)

set_option maxHeartbeats 850000 in
theorem verified (otp : Quartic) (veil : Fin 228 → Quartic)
    (frame : msg.suffix = WhirVeilOffsets.suffix otp veil ∧ msg.rhs = extValue otp)
    (data : Source (edge pr grind base) w ctx pr spec msg G src a tr.x)
    (gen : Built pr grind base w ctx fuel spec msg G src a tr)
    (nz : ∀ i, tr.batch.2 - WhirVeilWire.points (key tr.x) i ≠ 0) :
    answer (WhirMainWire.verify ctx fuel pr grind base spec msg G
      (wire pr grind base w ctx spec msg G src a tr otp veil)) w = some () := by
  obtain ⟨first,ok⟩ := WhirHonestCompleteHead.carry (edge pr grind base) w ctx pr fuel spec msg
    G src a tr.x _ otp veil (tail pr grind base ctx w (row a tr) tr.y tr.z tr.final tr.nonce)
    tr.batch frame data gen.first gen.batch nz
  rw [WhirMainWire.verify,success]
  exact ⟨_,first,accepted pr grind base ctx fuel w _ _ _ _ _ _ _
    (size pr grind base w ctx spec msg G src tr) ok gen.later⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteMain
