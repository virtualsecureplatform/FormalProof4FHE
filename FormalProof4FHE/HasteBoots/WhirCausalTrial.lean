module
public import FormalProof4FHE.HasteBoots.WhirCausalMachine
public import FormalProof4FHE.HasteBoots.WhirSeedTiming

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalTrial
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirGoldFour (K)
open WhirJointQueries (Log Seed Nonce powInput queryInput coord budget)
open WhirSharedMachine (first seen history)
open WhirMerkleCache (past onset prefix_seen)
open WhirFoldTransfer (Attempt valid success capSet sample)
open WhirSharedShake (shift)
open ObservationReplay (footprint Replayable agrees_append)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) {t b k : ℕ} {u : World} {s : Seed} {n : Nonce}

def Fresh (i t : ℕ) (s : Seed) (n : Nonce) (u : World) :=
  seen step (powInput s n) i start u = false ∧
  seen step (queryInput s n t) i start u = false

def Probe (i t : ℕ) (s : Seed) (n : Nonce) (u : World) :=
  let x := first step (history step i start u)
  x = some (powInput s n) ∨
    (x = some (queryInput s n t) ∧ seen step (queryInput s n t) (i+1) start u = true)

/-- Stop before the first nonempty read anywhere on either stream,
even if the requested interval misses every sampled byte. -/
theorem locate (t : ℕ) (hit : WhirFirstTouch.Seen (history step q start u).2 s n) :
    ∃ i : Fin q, Fresh step start i t s n u ∧ Probe step start i t s n u := by
  obtain ⟨d,hd⟩ := hit
  have hp : seen step (powInput s n) q start u = true :=
    List.any_eq_true.mpr ⟨_,hd,by simp [WhirSharedMachine.exposed]⟩
  obtain ⟨i,pi,_,hi⟩ := onset step start q u _ hp
  cases key : seen step (queryInput s n t) i start u with
  | false => exact ⟨i,⟨pi,key⟩,Or.inl hi⟩
  | true =>
    obtain ⟨j,qj,next,hj⟩ := onset step start i u _ key
    have pj : seen step (powInput s n) j start u = false := by
      exact Bool.eq_false_iff.mpr fun h => Bool.eq_false_iff.mp pi
        (prefix_seen step start j.isLt.le u _ h)
    exact ⟨⟨j,j.isLt.trans i.isLt⟩,⟨pj,qj⟩,Or.inr ⟨hj,next⟩⟩

abbrev Packet (X : Type) := Log X × Log X

/-- One replayable observation includes the 64-byte completions of
previously touched keys and a finite pool of auxiliary scalar reads. -/
def observe (i t m : ℕ) (u : World) : Execution (Packet (S ⊕ R)) :=
  let h := (past step start i u).run
  let a := (WhirCompletion.past step start i t m u).run
  WriterT.mk ((h,a.1),h.2 ++ a.2)

theorem replay (i t m : ℕ) : Replayable (observe step start i t m) := by
  have h := WhirMerkleCache.replay step start i
  have a := WhirCompletion.replay step start i t m
  constructor
  · intro w
    exact (agrees_append _ _ _).mpr ⟨h.truthful w,a.truthful w⟩
  · intro w v ok
    simp only [observe,WriterT.run_mk,agrees_append] at *
    rw [h.replay w v ok.1,a.replay w v ok.2]

theorem unseen (i : ℕ) (x : Input) (free : seen step x i start u = false) :
    ∀ j, (.inl (x,j) : Coordinate) ∉ footprint (past step start i u).run.2 := by
  apply CausalStreamExposure.unseen_coordinates
  change CausalStreamExposure.seen ((history step i start u).2.map WhirSharedMachine.view ++
    (WhirMerkleCache.keys (history step i start u).2).map (WhirMerkleCache.reveal u)) x = false
  rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],WhirSharedMachine.exposure]
  change (seen step x i start u || _) = false
  rw [free,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨o,ho,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
  simp [CausalStreamExposure.touches,WhirMerkleCache.reveal,bytes] at yes
  subst y
  exact Bool.eq_false_iff.mp free ((WhirMerkleCache.mem_keys _ _).mp hy)

theorem free (i m : ℕ) (len : s.1.length = 32) (h : Fresh step start i t s n u) :
    ∀ j, shift (coord (powInput s n) (queryInput s n t) t j) ∉
      footprint (observe step start i t m u).run.2 := by
  have safe : ∀ j, shift (coord (powInput s n) (queryInput s n t) t j) ∉
      footprint (past step start i u).run.2 := by
    intro j
    cases j with
    | inl l =>
      rw [coord,shift,ite_eq_left (WhirSharedShake.short s len n)]
      exact unseen step start i _ h.1 _
    | inr l =>
      simp only [coord,shift,ite_eq_right (WhirSharedShake.long s n t).ne']
      exact unseen step start i _ h.2 _
  have init : ∀ j, shift (coord (powInput s n) (queryInput s n t) t j) ∉
      footprint ((history step i start u).2.map WhirSharedMachine.view) := by
    intro j mem
    apply safe j
    rw [past,WriterT.run_mk,footprint,List.toFinset_append,union_biUnion]
    exact mem_union_left _ mem
  intro j hit
  rw [observe,WriterT.run_mk,footprint,List.toFinset_append,union_biUnion] at hit
  exact WhirCompletion.free m u init j ((mem_union.mp hit).resolve_left (safe j))

variable (pick : ℕ → Packet (S ⊕ R) → Attempt b k) (w : K) (d t g A : ℕ)

def event (i m : ℕ) : Set World :=
  {v | let a := pick i (observe step start i t m v).run.1
       a.seed.1.length = 32 ∧ Fresh step start i t a.seed a.nonce v ∧ success w d t g A a v}

theorem trial (i m : ℕ) (fits : b ≤ 64) :
    law (event step start pick w d t g A i m) ≤
      ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let f := fun p : Log (Packet (S ⊕ R)) => pick i p.1
  have h := WhirJointQueries.adaptive shift WhirSharedShake.shift_inj
    (past := observe step start i t m) (replay step start i t m)
    (fun p => powInput (f p).seed (f p).nonce)
    (fun p => queryInput (f p).seed (f p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (f p)) _ (fun _ => WhirFoldTransfer.cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  exact fun v hv => ⟨free step start i m hv.1 hv.2.1,hv.2.2⟩

def Covered (a : Attempt b k) (v : World) :=
  ∃ i : Fin q, Fresh step start i t a.seed a.nonce v ∧ Probe step start i t a.seed a.nonce v ∧
    ∀ᶠ m in Filter.atTop, pick i (observe step start i t m v).run.1 = a

theorem threshold (fits : b ≤ 64) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ v ∉ exc, ∀ a, Covered step start q pick t a v → valid w d t g a v →
        A ≤ (sample w d a.word a.alpha a.target).card * 2^k := by
  let e (i : Fin q) := {v | ∀ᶠ m in Filter.atTop, v ∈ event step start pick w d t g A i m}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have bound (i : Fin q) : law (e i) ≤
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
      let tails (n : ℕ) := {v | ∀ m ≥ n, v ∈ event step start pick w d t g A i m}
      have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
      refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
      · exact fun _ hv => Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hv)
      rw [mono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hv => hv n le_rfl)).trans
        (trial step start pick w d t g A i n fits)
    simpa [sum_const] using sum_le_sum (s := univ) (fun i _ => bound i)
  intro v out a cov ok
  obtain ⟨i,h,_,eq⟩ := cov
  by_contra miss
  apply out
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  filter_upwards [eq] with m hm
  simp only [event,Set.mem_ofPred_eq,hm]
  exact ⟨ok.1,h,WhirFoldTransfer.hit ok miss⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalTrial
