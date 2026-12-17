module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteRows

@[expose] public section
/-! Build a compact main payload using the actual four bounded nonce searches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePayload
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirHonestCompleteTables (src write decoded)
open WhirHonestCompleteMain (Trace edge wire)
open WhirHonestCompleteSupply (Issued covered)
open WhirHonestCompleteSchedule (mine)
open WhirHonestCompleteColumns (desc)
open WhirHonestCompleteHead (key Source)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)
open WhirLiftCache (Block)
open WhirTableWire (Layout layout Payload)
open WhirTableInput (Side passes parsed payload)
open WhirRootRegistration (root)
open WhirMultiProof (Quartic extValue)
open WhirAuxFork (Parent)
open WhirHonestCompleteSerialized (pack Written)
open WhirHonestCompleteRows (Encoded source)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (w : World) (log : List Observation)
    (a : Layout m r) (opened : ∀ i, ℕ → Block (a.tables.rows i) 1)
    (mask : ℕ → Block 4 1) (row : ℕ → K) (otp : Quartic) (veil : Fin 228 → Quartic)

def produce : Option (Payload a.tables) :=
  (answer (mine pr grind base ctx fuel spec msg (layout a) (src a opened mask) row) w).map
    (pack pr grind base ctx spec msg w a opened mask row otp veil)

theorem written (fallback : Payload a.tables)
    (frame : msg.suffix = WhirVeilOffsets.suffix otp veil ∧ msg.rhs = extValue otp)
    (roots : a.tables.desc = desc (layout a) (src a opened mask) w)
    (rows : Encoded pr w spec msg (layout a) (src a opened mask) row)
    (sub : covered pr grind base ctx fuel spec msg (layout a) (src a opened mask) row w log) :
    Written pr grind base ctx fuel spec msg w log a opened mask row otp veil
      ((produce pr grind base ctx fuel spec msg w a opened mask row otp veil).getD fallback) := by
  refine ⟨frame,roots,sub,?_⟩
  intro tr hit
  refine ⟨source pr grind base w ctx spec msg _ _ _ rows tr.x,?_⟩
  unfold produce
  rw [hit]
  rfl

theorem available (pos : 0 < fuel)
    (ok : WhirHonestCompleteClear.Safe pr fuel w log)
    (good : WhirHonestMining.Good g 267 w)
    (sub : covered pr grind base ctx fuel spec msg (layout a) (src a opened mask) row w log) :
    ∃ out, produce pr grind base ctx fuel spec msg w a opened mask row otp veil = some out := by
  obtain ⟨tr,hit,_⟩ := WhirHonestCompleteMined.mined pr grind base ctx fuel spec msg (layout a)
    (src a opened mask) row w log pos ok good sub
  unfold produce
  rw [hit]
  exact ⟨_,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePayload
