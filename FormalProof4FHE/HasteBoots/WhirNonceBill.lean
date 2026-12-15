module
public import FormalProof4FHE.HasteBoots.WhirNonceOverlap

@[expose] public section
/-! Recover every relevant earlier nonce from the verifier's observed
inputs. Rechecking its actual test rejects unrelated input encodings. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceBill
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Case Trace seen)
open WhirPreludeCases (logs)
open WhirNonceOverlap (earlier rejects safe bill)
open WhirInputSwitch (key)
open WhirPowRetries (cycle)
open WhirJointQueries (Seed powInput)
open WhirCompactSelection (fits)
open WhirForcedLifetime (uncertified)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (pick : ℕ → Case)

def decode (x : Input) :=
  TranscriptFrame.fromLittleEndian (x.drop (utf8 "WHIR-POW-v2" ++ s.1).length)

theorem decode_cycle {i : ℕ} (hi : i < 2^64) : decode s (cycle s i) = i := by
  unfold decode cycle powInput
  rw [List.drop_left]
  change TranscriptFrame.fromLittleEndian (TranscriptFrame.littleEndian 8 (i % 2^64)) = i
  rw [Nat.mod_eq_of_lt hi,TranscriptFrame.fromLittleEndian_littleEndian]
  simpa only [show 256^8 = 2^64 by norm_num] using hi

def indices (r : Trace) := ((seen r).image key).image (decode s)

def prior (r : Trace) (i : ℕ) :=
  (indices s r).filter fun j => j < i ∧ rejects b (cycle s) r j

theorem listed {r : Trace} {j : ℕ} (hj : j < 2^64) (h : rejects b (cycle s) r j) :
    j ∈ indices s r := by
  obtain ⟨x,m,_⟩ := h
  obtain ⟨a,t⟩ := Finset.mem_inter.mp m
  have eq : key x = cycle s j := by
    simp only [WhirNonceOverlap.test,WhirAdaptiveInputs.powTest,Finset.mem_insert,
      Finset.mem_singleton] at a
    rcases a with rfl|rfl|rfl <;> rfl
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨x,t,eq⟩,decode_cycle s hj⟩

theorem exact (r : Trace) {i : ℕ} (hi : i < 2^64) :
    prior b s r i = earlier b (cycle s) r i := by
  ext j
  simp only [prior,earlier,Finset.mem_filter,Finset.mem_range]
  exact and_iff_right_of_imp fun h => listed b s (h.1.trans hi) h.2

theorem size (r : Trace) (i : ℕ) :
    (prior b s r i).card ≤ (WhirMerkleCache.keys r).toFinset.card := by
  have sub : (seen r).image key ⊆ (WhirMerkleCache.keys r).toFinset := by
    intro x m
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp m
    exact List.mem_toFinset.mpr (WhirInputSwitch.observed r y h)
  exact (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (Finset.card_le_card sub))

theorem risk (check : ∀ i < 2^64, ∀ r ∈ logs ((pick i).withMode true).verifier,
    safe b (cycle s) r i ∧ fits (insert (pick i) ((prior b s r i).image pick))) :
    law (uncertified (WhirNonceSelector.step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 := by
  apply WhirNonceOverlap.risk b _ pick (WhirNonceSelector.wrap s)
  intro i hi r hr
  simpa only [bill,exact b s r hi] using check i hi r hr

theorem compact (mode : Bool)
    (small : ∀ i < 2^64, WhirCompactSelection.small (pick i) ∧ (pick i).pow18 = mode)
    (check : ∀ i < 2^64, ∀ r ∈ logs ((pick i).withMode true).verifier,
      safe b (cycle s) r i ∧ (prior b s r i).card ≤ if mode then 17 else 10) :
    law (uncertified (WhirNonceSelector.step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 := by
  apply WhirNonceOverlap.cycle_compact b pick s mode small
  intro i hi r hr
  simpa only [exact b s r hi] using check i hi r hr

end
end FormalProof4FHE.HasteBoots.WhirNonceBill
