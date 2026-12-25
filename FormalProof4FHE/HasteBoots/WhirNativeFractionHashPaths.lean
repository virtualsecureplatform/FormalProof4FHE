module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionHashCheck

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionHashPaths
open WhirNativeFractionRootMeter (meter weight)
open WhirNativeFractionMeter (Log answers)
open WhirNativeFractionVerifyMeter (sentBytes rateBlocks)
open WhirNativeFractionAuthTraffic (sponge)
open WhirNativeFractionInstanceGroups (groups)
open WhirNativeFractionAuthBase (row mask chain reduce)
open WhirMultiProof (Entry Group group)
open WhirGroupSlots (Row Table Accepted)
open WhirCacheAgreement (Commitments)
open WhirProofRounds (Opening authenticate)
open WhirProofProgram (Base base hash leaves level tree ensure verify)
open WhirForkExecution (Check next)
open WhirSharedMachine (shared)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open InputIndexedOracle (Input World)
noncomputable section

open WhirNativeFractionHashCheck (HashCheck one)
variable {w : World} {A : Type} (enc : ℕ → A → Input) (read : ℕ → A)

theorem leafChecks (js : List ℕ) : HashCheck w (leaves enc read js) := by
  induction js with
  | nil => exact HashCheck.pure _
  | cons i js ih =>
    rw [leaves]
    exact (one _).more fun _ => ih.more fun _ => HashCheck.pure _

theorem levelChecks (l : ℕ) (gs : List Group) : HashCheck w (level l gs) := by
  induction gs with
  | nil => exact HashCheck.pure _
  | cons g gs ih =>
    obtain ⟨_,_⟩ := g
    rw [level]
    exact (one _).more fun _ => ih.more fun _ => HashCheck.pure _

theorem pathChecks (rt : Digest) (h l : ℕ) (xs : List Entry) (zs : List Digest) :
    HashCheck w (tree rt h l xs zs) := by
  induction h generalizing l xs zs with
  | zero => rw [tree];exact (HashCheck.pure _).guard _
  | succ h ih =>
    rw [tree]
    split
    · exact HashCheck.pure _
    · exact (levelChecks _ _).more fun _ => ih _ _ _

theorem checks (rt : Digest) (h : ℕ) (js : List ℕ) (zs : List Digest) :
    HashCheck w (verify enc read rt h js zs) := by
  unfold verify
  exact (leafChecks enc read js).more fun _ => (pathChecks _ _ _ _ _).guard _

theorem forExtension {k : ℕ} (ctx rt : Digest) (r h : ℕ) (js : List ℕ) (op : Opening k) :
    HashCheck w (authenticate ctx rt r h js op) :=
  (checks _ _ _ _ _ _).guard _

theorem forRows (c : Commitments) (mr : Digest) (t : Table) (js : List ℕ) (b : Base)
    (prepared : Accepted (groups c) t) :
    HashCheck w (base (groups c) c mr t js b) := by
  rw [reduce c t mr js b prepared]
  apply HashCheck.guard
  suffices ∀ rs, HashCheck w (chain (row c js b) (mask c mr js b) rs) from this _
  intro rs
  induction rs with
  | nil => exact (checks _ _ _ _ _ _).guard _
  | cons r rs ih => exact (checks _ _ _ _ _ _).more fun _ => ih

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionHashPaths
