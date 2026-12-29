module
public import FormalProof4FHE.HasteBoots.WhirNoPowQueries
public import FormalProof4FHE.HasteBoots.HayateReplay

@[expose] public section
/-!
# No-PoW coset queries after folding

Agreement is tested on the folded word, with one value per position.
The verifier sorts and deduplicates the little-endian 64-bit draws.
Counting happens on the original byte vector, including every duplicate.
The quantum bound allows the adversary to choose the query input.
-/
namespace FormalProof4FHE.HasteBoots.HayateQuery

open WhirNoPowQueries HayateFiatShamir NativeIndexRequest
open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option exponentiation.threshold 1024

variable {bits t : ℕ} {X : Type}

def positions (bits : ℕ) (a : RawNoPow t) : List ℕ :=
  ((List.ofFn (typedDraws bits t a)).map Fin.val).mergeSort.dedup

def hits (good : Finset (Fin (2^bits))) (a : RawNoPow t) : Prop :=
  ∀ j ∈ positions bits a, j ∈ good.image Fin.val

theorem hits_iff (good : Finset (Fin (2^bits))) (a : RawNoPow t) :
    hits good a ↔ successNoPow good a := by
  unfold hits positions
  rw [WhirJointQueries.unique_iff]
  constructor
  · intro h i
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (h _
      (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
    exact (Fin.ext he : j = _) ▸ hj
  · intro h j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact Finset.mem_image.mpr ⟨_,h i,rfl⟩

/-- A tag includes the entire set of agreeing positions or enough data
    to reconstruct it. The fraction in this predicate is taken after
    folding. It is unrelated to the number of matching input lanes. -/
def bad (agr : ℚ) (good : Finset (Fin (2^bits))) (a : RawNoPow t) : Prop :=
  (good.card : ℚ) / 2^bits ≤ agr ∧ hits good a

theorem rate_le {agr : ℚ} (h0 : 0 ≤ agr) (fits : bits ≤ 64)
    (good : Finset (Fin (2^bits))) :
    rate (bad (t := t) agr) good ≤ ((agr^t : ℚ) : ℝ) := by
  let event := Finset.univ.filter (bad (t := t) agr good)
  have hn : Fintype.card (RawNoPow t) = 256^(t*8) := by
    simp [RawNoPow, InputIndexedOracle.Byte]
  have he : (event.card : ℚ) / Fintype.card (RawNoPow t) ≤ agr^t := by
    by_cases hg : (good.card : ℚ) / 2^bits ≤ agr
    · have hc := countNoPow fits good event (fun a ha =>
        (hits_iff _ _).mp (Finset.mem_filter.mp ha).2.2)
      rw [hn]
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
      rw [ratioNoPow fits]
      exact pow_le_pow_left₀ (by positivity) hg t
    · have hz : event = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hg (Finset.mem_filter.mp ha).2.1
      rw [hz, Finset.card_empty, Nat.cast_zero, zero_div]
      exact pow_nonneg h0 t
  simpa only [rate, event, Rat.cast_div, Rat.cast_natCast] using! (Rat.cast_le (K := ℝ)).mpr he

variable [Fintype X] [DecidableEq X] {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec X (RawNoPow t)) W A) (ρ : SubState A)

theorem quantum {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    {agr : ℚ} (h0 : 0 ≤ agr) (h1 : agr^t < 1) (fits : bits ≤ 64)
    (agree : X → Finset (Fin (2^bits))) (guess : (Σ B, W B) → X) :
    success I adv ρ (fun f b => bad agr (agree (guess b)) (f (guess b))) ≤
      ENNReal.ofReal ((agr^t : ℚ) : ℝ) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q))^2) := by
  exact find I adv ρ hq hQ (fun x => bad agr (agree x)) (fun _ => guess)
    (fun _ _ _ => rfl) (by positivity) (by exact_mod_cast h1) (fun x => rate_le h0 fits (agree x))


/-- One fixed input in the classical ideal stream. Other probes to that
    input require an exposure argument. -/
theorem classical_trial (tr : NativeTranscript.Transcript) (fits : bits ≤ 64)
    (good : Finset (Fin (2^bits))) {agr : ℚ} (cap : (good.card : ℚ) / 2^bits ≤ agr) (t : ℕ) :
    InputIndexedOracle.law {u |
      ∀ j ∈ (noPowPositions tr bits t u).mergeSort.dedup, j ∈ good.image Fin.val} ≤
      ENNReal.ofReal ((agr^t : ℚ) : ℝ) := by
  have h := single_trial_noPow (noPowQueryInput tr t) t fits good
  simp_rw [noPowPositions_eq]
  simp_rw [← hits_iff] at h
  exact h.trans (WhirRomSecurity.ofReal_rat_le_of_le (pow_le_pow_left₀ (by positivity) cap t))

open Protocol16VirtualAndQromSecurity WhirParameters WhirClassicalRounds LiftWhirAndGkr

def budget (sched : WhirSchedule) (i : Fin sched.numRounds) :=
  round7AgreementUpper (sched.roundLogInvRate i) ^ draws sched i

/-- The exact rational powers used by the query term. -/
theorem powers (prof : Protocol16BlowupProfile) :
    (∀ i, budget prof.pq128Schedules.1 i ≤ (1 : ℚ) / ((2^268 : ℕ) : ℚ)) ∧
    (∀ i, budget prof.pq128Schedules.2 i ≤ (1 : ℚ) / ((2^268 : ℕ) : ℚ)) ∧
    (∀ i, budget prof.classicalSchedules.1 i ≤ (1 : ℚ) / ((2^131 : ℕ) : ℚ)) ∧
    (∀ i, budget prof.classicalSchedules.2 i ≤ (1 : ℚ) / ((2^131 : ℕ) : ℚ)) := by
  cases prof <;> decide +kernel

theorem quantum_pq128 {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) {agr : ℚ} (h0 : 0 ≤ agr)
    (cap : agr^t ≤ (1 : ℚ) / ((2^268 : ℕ) : ℚ)) (fits : bits ≤ 64)
    (agree : X → Finset (Fin (2^bits))) (guess : (Σ B, W B) → X) :
    success I adv ρ (fun f b => bad agr (agree (guess b)) (f (guess b))) ≤
      ENNReal.ofReal (1 / (2^134 : ℝ)) := by
  have h1 : agr^t < 1 := cap.trans_lt (by norm_num)
  refine (quantum I adv ρ hq hQ h0 h1 fits agree guess).trans
    (HayateReplay.finding_cost qt qt' ?_)
  refine le_trans ((Rat.cast_le (K := ℝ)).mpr cap) ?_
  norm_num

end
end FormalProof4FHE.HasteBoots.HayateQuery
