module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix

@[expose] public section
/-! A single exception covers all states produced on this tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveTrial
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Separated)
open WhirHonestAdaptivePrefix (Framed prepend composed fresh)
open WhirCausalTrial (Packet Covered free observe Fresh)
open WhirHonestRankedTrial (count time rank stopped replayable)
open WhirGoldFour (K)
open WhirJointQueries (Log powInput queryInput budget)
open WhirFoldTransfer (Attempt valid capSet sample success)
open WhirSharedShake (shift)
open ObservationReplay (footprint)
open scoped Classical
noncomputable section

variable {X S R : Type} {b k : ℕ} (p : OracleProgram.Program X)
    (step : X → S → OracleMachine.Command S R) (start : X → S) (q : X → ℕ)
    (pick : X → ℕ → Packet (S ⊕ R) → Attempt b k)
    (w : X → K) (d t g A : ℕ)

def event (j m : ℕ) : Set World := {v |
  let x := answer p v
  let i := time (step x) (start x) (q x) t j v
  let a := pick x i (observe (step x) (start x) i t m v).run.1
  Framed v a.seed ∧ a.seed.1.length = 32 ∧ Fresh (step x) (start x) i t a.seed a.nonce v ∧
    success (w x) d t g A a v}

theorem trial (ok : Separated p) (j m : ℕ) (fits : b ≤ 64) :
    law (event p step start q pick w d t g A j m) ≤
      ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let read := fun x => stopped (step x) (start x) (q x) t j m
  let f := fun z : Log (X × ℕ × Packet (S ⊕ R)) => pick z.1.1 z.1.2.1 z.1.2.2
  have h := WhirJointQueries.adaptive shift WhirSharedShake.shift_inj
    (past := prepend p read) (composed p fun x => replayable (step x) (start x) (q x) t j m)
    (fun z => powInput (f z).seed (f z).nonce)
    (fun z => queryInput (f z).seed (f z).nonce t) t (2^(24-g)) fits
    (fun z => capSet (w z.1.1) d A (f z)) _ (fun _ => WhirFoldTransfer.cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  intro v hv
  refine ⟨?_,hv.2.2.2⟩
  intro r mem
  rw [prepend,WriterT.run_mk,footprint,List.toFinset_append,union_biUnion] at mem
  let x := answer p v
  let i := time (step x) (start x) (q x) t j v
  let a := pick x i (observe (step x) (start x) i t m v).run.1
  rcases mem_union.mp mem with old | later
  · exact fresh p ok hv.1 hv.2.1 a.nonce t r old
  · exact free (step x) (start x) i m hv.2.1 hv.2.2.1 r later

theorem threshold (sep : Separated p) (limit : ℕ) (fits : b ≤ 64) :
    ∃ exc : Set World, law exc ≤ (limit : ENNReal) *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ v ∉ exc, let x := answer p v
        count (step x) (start x) (q x) t v ≤ limit →
        ∀ a, Covered (step x) (start x) (q x) (pick x) t a v →
        Framed v a.seed → valid (w x) d t g a v →
        A ≤ (sample (w x) d a.word a.alpha a.target).card * 2^k := by
  let e (i : Fin limit) := {v | ∀ᶠ m in Filter.atTop, v ∈ event p step start q pick w d t g A i m}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have bound (i : Fin limit) : law (e i) ≤
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
      let tails (n : ℕ) := {v | ∀ m ≥ n, v ∈ event p step start q pick w d t g A i m}
      have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
      refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
      · exact fun _ hv => Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hv)
      rw [mono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hv => hv n le_rfl)).trans
        (trial p step start q pick w d t g A sep i n fits)
    simpa [sum_const] using sum_le_sum (s := univ) (fun i _ => bound i)
  intro v out x small a cov framed ok
  obtain ⟨i,h,probe,eq⟩ := cov
  obtain ⟨j,lt,when⟩ := rank (step x) (start x) (q x) i ok.1 h probe
  by_contra miss
  apply out
  refine Set.mem_iUnion.mpr ⟨⟨j,lt.trans_le small⟩,?_⟩
  filter_upwards [eq] with m hm
  simp only [event,Set.mem_ofPred_eq]
  dsimp only [x] at when
  rw [when,hm]
  exact ⟨framed,ok.1,h,WhirFoldTransfer.hit ok miss⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveTrial
