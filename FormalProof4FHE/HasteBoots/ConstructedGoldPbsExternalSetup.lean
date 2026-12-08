module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccounting
public import FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsSetup (leaves commitment observations observations_hashed KeyCommitment)
open ConstructedGoldPbsSetupExists (encodedPayload encodedPayload_encodes grid)
open ConstructedGoldPbsBlindSetup (BlindCommitment)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)
open NativeLookupRequestWire (Row)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run bind)
open NativeTranscript (Observation)
noncomputable section

/-- The payload is determined before any hash answer is read. -/
def rootProgram {h : ℕ} (payload : Fin (2^h) → Row) : Program Digest :=
  bind (NativeBabyBearRadixProgram.encodedMerkleProgram NativeGoldColumnAuthentication.encoding (leaves payload))
    fun tree => .pure tree.getRootValue

theorem root_run {h : ℕ} (payload : Fin (2^h) → Row) (world : World) :
    (run (rootProgram payload) world).run = (commitment world payload,observations world payload) := by
  simp only [rootProgram,OracleProgram.run_bind,ObservationReplay.run_bind,
    NativeBabyBearRadixProgram.encodedMerkleProgram_run,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  rfl

def switchRoot (bundle : Bundle) (psi : Goldilocks) (rows : Cipher goldilocksModulus (2^10)) : Program Digest :=
  let values := ConstructedGoldPbsSetupExists.line (2^10) (fun half => BlindRotationNTT.transform 10 psi (rows half))
  rootProgram (encodedPayload (parameters bundle .finalCoefficients)
    (ConstructedGoldPbsSetupExists.column_fits bundle) (grid _ values))

theorem switch_committed (bundle : Bundle) (psi : Goldilocks) (rows : Cipher goldilocksModulus (2^10)) (world : World) :
    KeyCommitment (parameters bundle .finalCoefficients) psi world (run (switchRoot bundle psi rows) world).run.2
      rows (run (switchRoot bundle psi rows) world).run.1 := by
  let values := ConstructedGoldPbsSetupExists.line (2^10) (fun half => BlindRotationNTT.transform 10 psi (rows half))
  let payload := encodedPayload (parameters bundle .finalCoefficients) (ConstructedGoldPbsSetupExists.column_fits bundle) (grid _ values)
  unfold switchRoot
  rw [root_run]
  refine ⟨grid _ values,payload,?_,encodedPayload_encodes _ _ _,rfl,(observations_hashed world _).1⟩
  intro length
  funext half index
  change ConstructedGoldPbsIncrementSplit.flat _ (NativeGoldKeySwitchMeaning.address (2^10) half index) = _
  rw [ConstructedGoldPbsSetupExists.flat_grid _ _ length values _
    (by rw [ConstructedGoldPbsSetupExists.layout bundle]; exact NativeGoldKeySwitchMeaning.address_bound _ half index)]
  exact ConstructedGoldPbsSetupExists.line_address _ _ half index

def blindRoot (bundle : Bundle) (psi : Goldilocks) (rows : Fin 728 → Cipher goldilocksModulus (2^10)) : Program Digest :=
  let values := ConstructedGoldPbsBlindSetup.line (fun round target => BlindRotationNTT.transform 10 psi (rows round target))
  rootProgram (encodedPayload (parameters bundle .coefficients)
    (ConstructedGoldPbsBlindSetup.column_fits bundle) (grid _ values))

theorem blind_committed (bundle : Bundle) (psi : Goldilocks) (rows : Fin 728 → Cipher goldilocksModulus (2^10)) (world : World) :
    BlindCommitment (parameters bundle .coefficients) psi world (run (blindRoot bundle psi rows) world).run.2
      rows (run (blindRoot bundle psi rows) world).run.1 := by
  let values := ConstructedGoldPbsBlindSetup.line (fun round target => BlindRotationNTT.transform 10 psi (rows round target))
  let payload := encodedPayload (parameters bundle .coefficients) (ConstructedGoldPbsBlindSetup.column_fits bundle) (grid _ values)
  unfold blindRoot
  rw [root_run]
  exact ⟨grid _ values,payload,fun r t => ConstructedGoldPbsBlindSetup.poly_grid bundle _ r t,
    encodedPayload_encodes _ _ _,rfl,(observations_hashed world _).1⟩

/-- Sequence a fixed-size family of independent root builders in index order. -/
def roots : (n : ℕ) → (Fin n → Program Digest) → Program (Fin n → Digest)
  | 0, _ => .pure Fin.elim0
  | n+1, f => bind (f 0) fun first => bind (roots n (fun i => f i.succ)) fun tail =>
      .pure (Fin.cons first tail)

theorem roots_at (n : ℕ) (f : Fin n → Program Digest) (world : World) (i : Fin n) :
    (run (roots n f) world).run.1 i = (run (f i) world).run.1 ∧
      (run (f i) world).run.2 ⊆ (run (roots n f) world).run.2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [roots,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨rfl,List.subset_append_left _ _⟩
    · obtain ⟨val,inc⟩ := ih (fun j => f j.succ) j
      exact ⟨val,List.Subset.trans inc (List.subset_append_right _ _)⟩

abbrev Key := NativePBS.PublicKey goldilocksModulus 1024 728 8 13

def blindFamily (bundle : Bundle) (psi : Goldilocks) (key : Key) (index : Fin 16) :=
  blindRoot bundle psi (fun round => key.blind round (decide (8 ≤ index.val)) ⟨index.val%8,Nat.mod_lt _ (by decide)⟩)

def keyRoots (bundle : Bundle) (psi : Goldilocks) (key : Key) : Program ((Fin 16 → Digest) × (Fin 13 → Digest)) :=
  bind (roots 16 (blindFamily bundle psi key)) fun blind =>
    bind (roots 13 (fun i => switchRoot bundle psi (key.switching i))) fun switching => .pure (blind,switching)

theorem keyRoots_honest (bundle : Bundle) (psi : Goldilocks) (key : Key) (world : World) :
    let out := (run (keyRoots bundle psi key) world).run
    ConstructedGoldPbsBlindSetup.blindCommitted (parameters bundle .coefficients) psi world out.2 (List.ofFn out.1.1) key ∧
      ∀ i, KeyCommitment (parameters bundle .finalCoefficients) psi world out.2 (key.switching i) (out.1.2 i) := by
  simp only [keyRoots,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  constructor
  · intro half level
    let k := ConstructedGoldPbsBlindSplit.slot half level
    have bound : k < 16 := by
      have := level.isLt
      unfold k ConstructedGoldPbsBlindSplit.slot
      cases half <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
    have side : decide (8 ≤ k) = half := by
      have := level.isLt
      unfold k ConstructedGoldPbsBlindSplit.slot
      cases half <;> simp only [↓reduceIte,Bool.false_eq_true,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
    have digit : (⟨k%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = level := by
      apply Fin.ext
      have := level.isLt
      unfold k ConstructedGoldPbsBlindSplit.slot
      cases half <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
    obtain ⟨same,inc⟩ := roots_at 16 (blindFamily bundle psi key) world ⟨k,bound⟩
    refine ⟨(run (blindFamily bundle psi key ⟨k,bound⟩) world).run.1,?_,ConstructedGoldPbsBlindSetup.blindCommitment_mono _ psi world _ _
      (List.Subset.trans inc (List.subset_append_left _ _)) _ _ ?_⟩
    · change (List.ofFn _)[k]? = _
      simp only [List.getElem?_ofFn,bound,↓reduceDIte]
      exact congrArg some same
    · have h := blind_committed bundle psi (fun round => key.blind round (decide (8 ≤ k)) ⟨k%8,Nat.mod_lt _ (by decide)⟩) world
      have eqRows : (fun round => key.blind round (decide (8 ≤ k)) ⟨k%8,Nat.mod_lt _ (by decide)⟩) =
          (fun round => key.blind round half level) := by rw [side,digit]
      exact Eq.mp (congrArg (fun rows => BlindCommitment (parameters bundle .coefficients) psi world
        (run (blindFamily bundle psi key ⟨k,bound⟩) world).run.2 rows
        (run (blindFamily bundle psi key ⟨k,bound⟩) world).run.1) eqRows) h
  · intro i
    obtain ⟨same,inc⟩ := roots_at 13 (fun i => switchRoot bundle psi (key.switching i)) world i
    rw [same]
    exact ConstructedGoldPbsSetup.keyCommitment_mono _ psi world _ _ (List.Subset.trans inc (List.subset_append_right _ _)) _ _ (switch_committed bundle psi _ world)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
