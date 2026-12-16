module
public import FormalProof4FHE.HasteBoots.WhirProbeCache
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestMainTrial
open WhirCacheTrial (inspect replay free)
open Finset
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Separated)
open WhirHonestAdaptivePrefix (Framed prepend composed)
open InputIndexedOracle NativeTranscript ObservationReplay OracleHistoryCharge
open WhirSharedShake WhirJointQueries WhirMachinePrefixes MeasureTheory
open WhirFoldTransfer (Attempt fresh success capSet cap_card valid unused hit)
open WhirGoldFour (K)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirShortCache (restrict)
open scoped Classical
noncomputable section

variable {X S R : Type} (pre : OracleProgram.Program X) {b k : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pick : X → Cache → Fin (q+1) → Log (S ⊕ R) → Attempt b k)

def event (w : K) (d t g A : ℕ) (i : Fin (q+1)) (m : ℕ) : Set World :=
  {u | let h := WhirSharedMachine.history step i.val start u
       let a := pick (answer pre u) (restrict (cache step start i u)) i (WhirCompletion.ticket step start i.val t m u)
       Framed u a.seed ∧ a.seed.1.length = 32 ∧
       728 < (queryInput a.seed a.nonce t).length ∧ fresh t a h.2 ∧ success w d t g A a u}

theorem finite_trial (sep : Separated pre) (m : ℕ) (w : K) (d t g A : ℕ) (i : Fin (q+1)) (fits : b ≤ 64) :
    law (event pre step start q pick w d t g A i m) ≤
    ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let choose := fun p : Log (X × Cache × Log (S ⊕ R)) => pick p.1.1 p.1.2.1 i p.1.2.2
  have h := WhirJointQueries.adaptive WhirSharedShake.shift WhirSharedShake.shift_inj
    (past := prepend pre (fun _ => inspect step start i.val t m))
     (composed pre fun _ => replay step start i.val t m)
    (fun p => powInput (choose p).seed (choose p).nonce)
    (fun p => queryInput (choose p).seed (choose p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (choose p)) _ (fun _ => cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  intro u hu
  let a := pick (answer pre u) (restrict (cache step start i u)) i (WhirCompletion.ticket step start i t m u)
  refine ⟨?_,hu.2.2.2.2⟩
  intro j mem
  rw [prepend,WriterT.run_mk,footprint,List.toFinset_append,union_biUnion] at mem
  rcases mem_union.mp mem with old | later
  · exact WhirHonestAdaptivePrefix.fresh pre sep hu.1 hu.2.1 a.nonce t j old
  · exact free step start (m := m) (a := a) hu.2.2.1 hu.2.2.2.1 j later


/-- Passing to eventual identification does not add a union cost for
the auxiliary log length. No measurability of the selector is needed. -/
theorem trial (sep : Separated pre) (w : K) (d t g A : ℕ) (i : Fin (q+1)) (fits : b ≤ 64) :
    law {u | ∀ᶠ m in Filter.atTop, u ∈ event pre step start q pick w d t g A i m} ≤
    ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let tails (n : ℕ) := {u | ∀ m ≥ n, u ∈ event pre step start q pick w d t g A i m}
  have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
  refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
  · intro u hu
    exact Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hu)
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hu => hu n le_rfl)).trans
    (finite_trial pre step start q pick sep n w d t g A i fits)


open WhirProbeCache (Local cost protect)
open NativeRootMessage (Digest)
open WhirFoldTransfer (covered sample)
variable (t : ℕ) {n : ℕ}
    (root : Fin n → Log (S ⊕ R) → Digest) (depth : Fin n → ℕ)

theorem uniform (sep : Separated pre) (small : ∀ j, depth j ≤ 15) (locality : ∀ x, Local q root depth (pick x))
    (fits : b ≤ 64) (w : K) (d g A : ℕ) :
    ∃ exc : Set World, law exc ≤ (n : ENNReal) * cost q + ((q+1 : ℕ) : ENNReal) *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ u ∉ exc, ∀ a : Attempt b k,
        Framed u a.seed → 728 < (queryInput a.seed a.nonce t).length →
        covered step start q (pick (answer pre u) (cache step start q u)) t a u →
        valid w d t g a u → A ≤ (sample w d a.word a.alpha a.target).card * 2^k := by
  choose e sz ok using fun j => protect step start q t (root j) (depth j) (small j)
  let bad := fun i => {u | ∀ᶠ m in Filter.atTop,
    u ∈ event pre step start q pick w d t g A i m}
  refine ⟨(⋃ j, e j) ∪ (⋃ i, bad i),(measure_union_le _ _).trans
    (add_le_add ((measure_iUnion_fintype_le law e).trans ?_)
      ((measure_iUnion_fintype_le law bad).trans ?_)),?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun j _ => sz j
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => trial pre step start q pick sep w d t g A i fits
  intro u out a frame long cover pass
  by_contra miss
  obtain ⟨i,free,stop⟩ := WhirFoldTransfer.first step start q t a u
  apply out
  right
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  filter_upwards [cover i free stop] with m eq
  have same := locality (answer pre u) (restrict (cache step start i u)) (cache step start q u)
    i (WhirCompletion.ticket step start i t m u) (by
      intro j
      simp only [WhirCompletion.ticket,WhirCompletion.strip_pool]
      exact ok j u (fun h => out (.inl (Set.mem_iUnion.mpr ⟨j,h⟩))) i)
  simp only [event,Set.mem_ofPred_eq,same,eq]
  exact ⟨frame,pass.1,long,free,WhirFoldTransfer.hit pass miss⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestMainTrial
