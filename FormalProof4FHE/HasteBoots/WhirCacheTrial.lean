module
public import FormalProof4FHE.HasteBoots.WhirShortCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCacheTrial
open InputIndexedOracle NativeTranscript ObservationReplay OracleHistoryCharge
open WhirSharedShake WhirJointQueries WhirMachinePrefixes MeasureTheory
open WhirFoldTransfer (Attempt fresh success capSet cap_card valid unused hit)
open WhirGoldFour (K)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirShortCache (restrict)
open scoped Classical
noncomputable section

variable {S R : Type} {b k : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pick : Cache → Fin (q+1) → Log (S ⊕ R) → Attempt b k)

def inspect (i t m : ℕ) (u : World) : Execution (Cache × Log (S ⊕ R)) := do
  let c ← WhirShortCache.inspect step start i u
  let h ← WhirCompletion.past step start i t m u
  return (c,h)

theorem replay (i t m : ℕ) : Replayable (inspect step start i t m) := by
  apply bind_replay (WhirShortCache.replay step start i)
  intro c
  exact bind_replay (WhirCompletion.replay step start i t m) (fun _ => pure_replay _)

theorem free {i t m : ℕ} {a : Attempt b k} {u : World}
    (long : 728 < (queryInput a.seed a.nonce t).length)
    (h : fresh t a (WhirSharedMachine.history step i start u).2) :
    ∀ j, WhirSharedShake.shift (coord (powInput a.seed a.nonce) (queryInput a.seed a.nonce t) t j) ∉
      footprint (inspect step start i t m u).run.2 := by
  intro j hj
  simp only [inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil] at hj
  obtain ⟨o,ho,mem⟩ := Finset.mem_biUnion.mp hj
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with old|rest
  · exact WhirShortCache.free step start long h j
      (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr old,mem⟩)
  · exact WhirCompletion.free m u h j (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr rest,mem⟩)

def event (w : K) (d t g A : ℕ) (i : Fin (q+1)) (m : ℕ) : Set World :=
  {u | let h := WhirSharedMachine.history step i.val start u
       let a := pick (restrict (cache step start i u)) i (WhirCompletion.ticket step start i.val t m u)
       728 < (queryInput a.seed a.nonce t).length ∧ fresh t a h.2 ∧ success w d t g A a u}

theorem finite_trial (m : ℕ) (w : K) (d t g A : ℕ) (i : Fin (q+1)) (fits : b ≤ 64) :
    law (event step start q pick w d t g A i m) ≤
    ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let past := inspect step start i.val t m
  let choose := fun p : Log (Cache × Log (S ⊕ R)) => pick p.1.1 i p.1.2
  have h := WhirJointQueries.adaptive WhirSharedShake.shift WhirSharedShake.shift_inj
    (past := past) (replay step start i.val t m)
    (fun p => powInput (choose p).seed (choose p).nonce)
    (fun p => queryInput (choose p).seed (choose p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (choose p)) _ (fun _ => cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  intro u hu
  let a := pick (restrict (cache step start i u)) i (WhirCompletion.ticket step start i t m u)
  exact ⟨free step start (m := m) (a := a) hu.1 hu.2.1,hu.2.2⟩


/-- Passing to eventual identification does not add a union cost for
the auxiliary log length. No measurability of the selector is needed. -/
theorem trial (w : K) (d t g A : ℕ) (i : Fin (q+1)) (fits : b ≤ 64) :
    law {u | ∀ᶠ m in Filter.atTop, u ∈ event step start q pick w d t g A i m} ≤
    ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let tails (n : ℕ) := {u | ∀ m ≥ n, u ∈ event step start q pick w d t g A i m}
  have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
  refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
  · intro u hu
    exact Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hu)
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hu => hu n le_rfl)).trans
    (finite_trial step start q pick n w d t g A i fits)


end
end FormalProof4FHE.HasteBoots.WhirCacheTrial
