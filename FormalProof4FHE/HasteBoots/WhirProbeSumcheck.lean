module
public import FormalProof4FHE.HasteBoots.WhirProbeFold

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeSumcheck
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared history)
open WhirPriorScalars (View rate Ready Request)
open WhirScalarRoots (Reads price)
open WhirGoldFour (K)
open WhirProbeFold (Limited)
open WhirOodBinding (BlockTrace Pulled Holds Root put canonical slots ShiftTrace)
open WhirSharedSumcheck (Trace State Shift backward dot gammaTag shift_back)
open WhirCandidateLedger (Slot)
open WhirAuxLinear (trap)
open WhirGamma (completed)
open WhirClassicalRounds (Certificate)
open WhirSharedSumcheck (alphaTag)
open scoped Classical
noncomputable section

variable {S R : Type} {n N b k d E : ℕ} {agr : ℚ}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ) (pr : Digest)
    (r : Cache → ℕ) (plan : (c : Cache) → Fin (r c) → Request)

theorem rounds (state : (c : Cache) → Input → View (r c) → State K) (msg : Input → Fin 3 → K)
    (limited : Limited pr r plan state n) :
    ∃ exc : Set World, law exc ≤ price q n + rate q 2 ∧
    ∀ u ∉ exc, ∀ xs pre s last t,
      Trace pr (plan (cache step start q u)) (state (cache step start q u)) msg u (history step q start u).2 xs pre s last t →
      t.Correct → s.Correct := by
  obtain ⟨exc,sz,clean⟩ := WhirScalarRoots.charge step start q pr alphaTag r plan state limited
    (fun key s => trap (s.gap (msg key))) 2
    (fun _ _ => WhirAuxLinear.count _)
  refine ⟨exc,sz,?_⟩
  intro u out xs
  induction xs with
  | nil =>
    intro pre s last t run
    rw [Trace] at run
    rw [run.2]
    exact id
  | cons x xs ih =>
    intro pre s last t run ok
    rw [Trace] at run
    obtain ⟨bytes,post,v,ready,same,even,eq,done,rest⟩ := run
    have h := clean u out _ _ _ done v ready
    rw [same] at h
    exact backward _ _ x even eq h (ih _ _ _ _ rest ok)

theorem block_sound (states : (c : Cache) → Slot → Input → View (r c) → State K)
    (msg : Input → Fin 3 → K) (limited : ∀ i, Limited pr r plan (fun c => states c i) n) :
    ∃ exc : Set World, law exc ≤ (2^36 : ENNReal) * (price q n + rate q 2) ∧
    ∀ u ∉ exc, ∀ (src : Root (d+k)) (α : Fin k → K) (s e : State K) target,
      BlockTrace step start q pr (plan (cache step start q u)) (states (cache step start q u)) msg u src α s e →
      Pulled src α target → (put e target).Correct → Holds src s := by
  obtain ⟨exc,sz,good⟩ := slots _ ((price q n + rate q 2))
    (fun i => rounds step start q pr r plan (fun c => states c i) msg (limited i))
  refine ⟨exc,sz,?_⟩
  intro u outside src α s e target tr h ok
  obtain ⟨i,near,eq⟩ := canonical h
  obtain ⟨pre,last,run⟩ := tr.2 i near
  refine ⟨i,near,good u outside i _ pre _ last _ run ?_⟩
  change dot e.size _ e.weight = e.sigma
  change dot e.size target e.weight = e.sigma at ok
  rw [← ok,dot,dot,tr.1]
  exact sum_congr rfl (fun j hj => by rw [eq j (mem_range.mp hj)]; rfl)



def fails (s : Shift) (x : K) := s.count ≤ 107 ∧ trap s.gaps x

theorem small (s : Shift) : (univ.filter (fails s)).card ≤ 107 := by
  by_cases h : s.count ≤ 107
  · unfold fails
    simp only [h,true_and]
    exact (WhirAuxLinear.count _).trans h
  · unfold fails
    simp [h]

theorem shift_sound (shifts : (c : Cache) → Slot → Input → View (r c) → Shift)
    (limited : ∀ i, Limited pr r plan (fun c => shifts c i) n) :
    ∃ exc : Set World, law exc ≤ (2^36 : ENNReal) * (price q n + rate q 107) ∧
    ∀ u ∉ exc, ∀ i c γ, ShiftTrace step start q pr (plan (cache step start q u)) (shifts (cache step start q u)) u i c γ →
      (c.next γ).Correct → c.base.Correct ∧ c.Points := by
  obtain ⟨exc,sz,good⟩ := slots _ ((price q n + rate q 107))
    (fun i => WhirScalarRoots.charge step start q pr gammaTag r plan (fun c => shifts c i)
      (limited i) (fun _ => fails) 107 (fun _ => small))
  refine ⟨exc,sz,?_⟩
  rintro u outside i c γ ⟨pre,post,v,ready,rfl,done,le⟩
  exact shift_back _ _ (fun h => good u outside i pre post γ done v ready ⟨le,h⟩)

end
end FormalProof4FHE.HasteBoots.WhirProbeSumcheck
