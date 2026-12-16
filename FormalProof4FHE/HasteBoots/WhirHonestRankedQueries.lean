module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryRank
public import FormalProof4FHE.HasteBoots.WhirHonestStoppedRecovery

@[expose] public section
/-! Count every distinct input ending in the actual request frame.
The rate applies jointly with the count bound, with no conditioning. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRankedQueries
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirSharedMachine (first history seen)
open WhirMerkleCache (cache cut)
open WhirRoundBinding (Claim checked data)
open WhirRoundExposure (Pick indices)
open WhirRoundFold (passing bits)
open WhirRoundProximity (minimum)
open WhirRoundRecovery (rate)
open WhirRoundCertificate (cost)
open WhirHonestQueryRank (exposedKeys locate stop)
open WhirHonestStoppedRecovery (sampled enough)
open WhirStoppedCache (frozenCache before unseen)
open WhirJointQueries (Seed Nonce queryInput)
open scoped Classical
noncomputable section

def matchesQuery (t : ℕ) (x : Input) :=
  ∃ pre : Input, x = pre ++ TranscriptFrame.encode
    ⟨2,utf8 "WHIR coset queries v1",TranscriptFrame.littleEndian 8 (t*8)⟩

theorem matches_input (t : ℕ) (s : Seed) (n : Nonce) :
    matchesQuery t (queryInput s n t) := ⟨_,rfl⟩

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
  (i : Fin 4) (t : ℕ) (reader : Input → WhirMultiProof.Cache → Claim i)

def count (w : World) := (exposedKeys step start (matchesQuery t) q w).card

theorem count_le (w : World) : count step start q t w ≤ q :=
  (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans
      (OracleMachineExposure.log_length_le step q start (WhirSharedMachine.shared w))))

def valid (w : World) := ∀ x, matchesQuery t x → seen step x q start w = true →
  let a := reader x (frozenCache step start q x w)
  let final := cache step start q w
  checked a final (indices (bits i) t x w) → minimum i ≤ (passing i (data a final)).card

def key : Pick S A Input := fun h _ => (first step h).getD []

def choose : Pick S A (Claim i) := fun h c => reader (key step h c) c

def price (q : ℕ) (i : Fin 4) (t m : ℕ) :=
  (m : ENNReal) * (cost q + rate (fun _ => t) i)

theorem bound (m : ℕ) :
    law {w | count step start q t w ≤ m ∧ ¬ valid step start q i t reader w} ≤ price q i t m := by
  let atRank := fun n : Fin m => stop step (matchesQuery t) n.val
  let failure := fun n : Fin m => {w | ¬ enough step start (atRank n) q i
    (choose step i reader) (fun _ => t) (key step) w}
  refine (measure_mono (t := ⋃ n, failure n) ?_).trans
    ((measure_iUnion_fintype_le law failure).trans ?_)
  · rintro w ⟨cap,bad⟩
    by_contra no
    apply bad
    intro x matchX seenX
    obtain ⟨n,lt,eq,hit⟩ := locate step start (matchesQuery t) q w x matchX seenX
    let j : Fin m := ⟨n,lt.trans_le cap⟩
    have ok : enough step start (atRank j) q i (choose step i reader) (fun _ => t) (key step) w :=
      Classical.byContradiction fun h => no (Set.mem_iUnion.mpr ⟨j,h⟩)
    rw [eq] at hit
    simp only [enough,WhirHonestStoppedQuery.read,WhirRoundExposure.pick,choose,key,
      show atRank j = stop step (matchesQuery t) n from rfl,hit,Option.getD_some,eq] at ok
    exact ok (unseen step start q x w)
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,price] using
      Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ => sampled step start (atRank j)
        q i (choose step i reader) (fun _ => t) (key step))

end
end FormalProof4FHE.HasteBoots.WhirHonestRankedQueries
