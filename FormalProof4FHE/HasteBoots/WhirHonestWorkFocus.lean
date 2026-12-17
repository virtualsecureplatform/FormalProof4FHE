module
public import FormalProof4FHE.HasteBoots.WhirTrialReplay
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix

import all Init.Data.String.Defs
@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkFocus
open WhirCausalTrial (Packet observe replay event Covered free)
open WhirHonestQueryRank (stop exposedKeys)
open WhirMerkleCache (cut)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirGoldFour (K)
open WhirJointQueries (Log Seed Nonce powInput queryInput coord budget)
open WhirSharedMachine (first seen history)
open WhirMerkleCache (past)
open WhirFoldTransfer (Attempt valid capSet sample)
open WhirSharedShake (shift)
open ObservationReplay (Replayable)
open WhirHonestNonceScope (Outside outsideTrials)
open WhirHonestAdaptivePrefix (Framed)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) {t b k : ℕ} {u : World} {s : Seed} {n : Nonce}

/-- Include both streams, even for attempts that never finish. -/
def relevant (t : ℕ) (x : Input) :=
  WhirHonestRankedTrial.relevant t x ∧ ¬ outsideTrials x

theorem pow (len : s.1.length = 32) (t : ℕ) (n : Nonce) :
    relevant t (powInput s n) := by
  have apart (x : Input) (h : Outside x) : x ≠ powInput s n := by
    rintro rfl
    rcases h with big | ⟨ys,eq⟩
    · rw [WhirSharedShake.short s len n] at big
      exact Nat.lt_irrefl _ big
    · have ne : (utf8 "WHIR-POW-v2").head? ≠
          (utf8 "HasteBoots consumed field bytes v1").head? := by decide +kernel
      have diff := congrArg List.head? eq
      have front (x y : Input) (h : x ≠ []) : (x ++ y).head? = x.head? :=
        by cases x with
          | nil => exact (h rfl).elim
          | cons => rfl
      rw [powInput,List.append_assoc,front (utf8 "WHIR-POW-v2") _ (by decide +kernel),
        front (utf8 "HasteBoots consumed field bytes v1") _ (by decide +kernel)] at diff
      exact ne diff
  exact ⟨⟨s,len,n,Or.inl rfl⟩,fun h => apart _ h.1 rfl⟩

theorem coset (len : s.1.length = 32) (frame : Framed u s) (t : ℕ) (n : Nonce) :
    relevant t (queryInput s n t) := by
  obtain ⟨tr,h,rfl⟩ := frame
  exact ⟨⟨_,len,n,Or.inr rfl⟩,fun ok => WhirHonestCosetFrame.blocked tr h u n t ok.2⟩

def count (t : ℕ) (v : World) := (exposedKeys step start (relevant t) q v).card

theorem count_le (t : ℕ) (v : World) : count step start q t v ≤ q :=
  (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans
      (OracleMachineExposure.log_length_le step q start (WhirSharedMachine.shared v))))

def time (t j : ℕ) := cut step start (stop step (relevant t) j) q

theorem rank (i : Fin q) (len : s.1.length = 32)
    (frame : Framed u s) (fresh : WhirCausalTrial.Fresh step start i t s n u)
    (probe : WhirCausalTrial.Probe step start i t s n u) :
    ∃ j < count step start q t u, time step start q t j u = i := by
  have key : ∃ x, relevant t x ∧ first step (history step i start u) = some x ∧
      seen step x i start u = false := by
    rcases probe with h | ⟨h,_⟩
    · exact ⟨_,pow len t n,h,fresh.1⟩
    · exact ⟨_,coset len frame t n,h,fresh.2⟩
  obtain ⟨x,ok,hit,no⟩ := key
  obtain ⟨j,lt,eq,atTime⟩ := WhirHonestQueryRank.locate step start (relevant t) q u x ok
    (WhirLiftFreeze.observed step start q u i x hit)
  refine ⟨j,lt,le_antisymm (eq.le.trans ?_) ?_⟩
  · exact WhirTrialReplay.minimum step start q (fun _ h => first step h = some x) hit
  · by_contra! early
    exact Bool.false_ne_true (no.symm.trans
      (WhirLiftFreeze.observed step start i u ⟨_,early⟩ x atTime))

def stopped (t j m : ℕ) (v : World) : Execution (ℕ × Packet (S ⊕ R)) :=
  let i := time step start q t j v
  let o := (observe step start i t m v).run
  WriterT.mk ((i,o.1),o.2)

theorem replayable (t j m : ℕ) : Replayable (stopped step start q t j m) := by
  constructor
  · exact fun v => (replay step start (time step start q t j v) t m).truthful v
  intro v w h
  let i := time step start q t j v
  have obs := (replay step start i t m).replay v w h
  have prior : (past step start i w).run = (past step start i v).run :=
    congrArg (fun z => z.1.1) obs
  have eq : time step start q t j w = i :=
    WhirMerkleCache.cut_stable step start _ q i v w prior le_rfl
  unfold stopped
  rw [eq]
  dsimp only
  rw [obs]

variable (pick : ℕ → Packet (S ⊕ R) → Attempt b k) (w : K) (d t g A : ℕ)

theorem trial (j m : ℕ) (fits : b ≤ 64) :
    law {v | v ∈ event step start pick w d t g A (time step start q t j v) m} ≤
      ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let f := fun p : Log (ℕ × Packet (S ⊕ R)) => pick p.1.1 p.1.2
  have h := WhirJointQueries.adaptive shift WhirSharedShake.shift_inj
    (past := stopped step start q t j m) (replayable step start q t j m)
    (fun p => powInput (f p).seed (f p).nonce)
    (fun p => queryInput (f p).seed (f p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (f p)) _ (fun _ => WhirFoldTransfer.cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  exact fun v hv => ⟨free step start (time step start q t j v) m hv.1 hv.2.1,hv.2.2⟩

theorem threshold (limit : ℕ) (fits : b ≤ 64) :
    ∃ exc : Set World, law exc ≤ (limit : ENNReal) *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ v ∉ exc, count step start q t v ≤ limit → ∀ a, Covered step start q pick t a v → Framed v a.seed → valid w d t g a v →
        A ≤ (sample w d a.word a.alpha a.target).card * 2^k := by
  let e (i : Fin limit) := {v | ∀ᶠ m in Filter.atTop, v ∈ event step start pick w d t g A (time step start q t i v) m}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have bound (i : Fin limit) : law (e i) ≤
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
      let tails (n : ℕ) := {v | ∀ m ≥ n, v ∈ event step start pick w d t g A (time step start q t i v) m}
      have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
      refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
      · exact fun _ hv => Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hv)
      rw [mono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hv => hv n le_rfl)).trans
        (trial step start q pick w d t g A i n fits)
    simpa [sum_const] using sum_le_sum (s := univ) (fun i _ => bound i)
  intro v out small a cov frame ok
  obtain ⟨i,h,probe,eq⟩ := cov
  obtain ⟨j,lt,when⟩ := rank step start q i ok.1 frame h probe
  by_contra miss
  apply out
  refine Set.mem_iUnion.mpr ⟨⟨j,lt.trans_le small⟩,?_⟩
  filter_upwards [eq] with m hm
  rw [when]
  simp only [event,Set.mem_ofPred_eq,hm]
  exact ⟨ok.1,h,WhirFoldTransfer.hit ok miss⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkFocus
