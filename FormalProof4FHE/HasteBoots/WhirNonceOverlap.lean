module
public import FormalProof4FHE.HasteBoots.WhirNonceSelector

@[expose] public section
/-! Charge a nonce selector by earlier hits that a single accepting
verifier log could invalidate. Only the three tested bytes matter. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceOverlap
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace seen)
open WhirPreludeCases (logs tape)
open WhirNonceSelector (first step hit exhausted)
open WhirAdaptiveInputs (powTest)
open WhirSelectionBias (force)
open WhirCompactSelection (fits charge)
open WhirForcedLifetime (uncertified)
open scoped Classical
noncomputable section

variable (b : ℕ) (schedule : ℕ → Input) (pick : ℕ → Case)

def test (i : ℕ) := powTest (2^(24-b)) (schedule i)

def rejects (r : Trace) (i : ℕ) :=
  ∃ x ∈ (test b schedule i).coords ∩ seen r, tape r x ∉ (test b schedule i).allowed x

def safe (r : Trace) (i : ℕ) :=
  Disjoint (test b schedule i).coords (seen r) ∨ rejects b schedule r i

theorem real {r : Trace} {i : ℕ} {w : World}
    (ok : safe b schedule r i) (win : force r w ∈ hit b schedule i) :
    w ∈ hit b schedule i := by
  rcases ok with dis|⟨x,h,no⟩
  · intro x hx
    have ne := Finset.disjoint_left.mp dis hx
    simpa only [force,ite_eq_right ne] using win x hx
  · obtain ⟨a,m⟩ := Finset.mem_inter.mp h
    exact (no (by simpa only [test,force,ite_eq_left m] using win x a)).elim

theorem lost {r : Trace} {i : ℕ} {w : World}
    (yes : w ∈ hit b schedule i) (no : force r w ∉ hit b schedule i) :
    rejects b schedule r i := by
  by_contra h
  apply no
  intro x hx
  by_cases m : x ∈ seen r
  · have a : tape r x ∈ (test b schedule i).allowed x :=
      by_contra fun neg => h ⟨x,Finset.mem_inter.mpr ⟨hx,m⟩,neg⟩
    simpa only [test,force,ite_eq_left m] using a
  · simpa only [force,ite_eq_right m] using yes x hx

def earlier (r : Trace) (i : ℕ) := (Finset.range i).filter (rejects b schedule r)

def bill (r : Trace) (i : ℕ) :=
  insert (pick i) ((earlier b schedule r i).image pick)

def eligible (n : ℕ) (w : World) := (Finset.range n).filter fun i =>
  ∃ r ∈ logs ((pick i).withMode true).verifier, first b schedule i (force r w)

/-- Pick the latest replay winner. Every earlier replay winner was
already passing on the original tape and must be erased by this log. -/
theorem cover (n : ℕ) (w : World)
    (ok : ∀ i ∈ eligible b schedule pick n w,
      ∀ r ∈ logs ((pick i).withMode true).verifier, safe b schedule r i)
    (ne : (eligible b schedule pick n w).Nonempty) :
    ∃ i ∈ eligible b schedule pick n w, ∃ r ∈ logs ((pick i).withMode true).verifier,
      WhirReplayPool.pool (step b schedule pick) (.inl 0) n w ⊆ bill b schedule pick r i := by
  let i := (eligible b schedule pick n w).max' ne
  have m : i ∈ eligible b schedule pick n w := Finset.max'_mem _ _
  obtain ⟨r,hr,win⟩ := (Finset.mem_filter.mp m).2
  refine ⟨i,m,r,hr,?_⟩
  intro c hc
  obtain ⟨t,ht,out⟩ := (WhirReplayPool.member _ _ _ _ _).mp hc
  obtain ⟨j,hj,eq,h⟩ := (WhirNonceSelector.selected b schedule pick n _ c).mp out
  subst c
  have mem : j ∈ eligible b schedule pick n w :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,t,ht,h⟩
  rcases (show j ≤ i from Finset.le_max' _ _ mem).eq_or_lt with e|lt
  · rw [e]
    exact Finset.mem_insert_self _ _
  have reject := lost b schedule (real b schedule (ok j mem t ht) h.1) (win.2 j lt)
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,reject⟩,rfl⟩)

theorem risk {q : ℕ} (all : exhausted schedule q)
    (check : ∀ i < q, ∀ r ∈ logs ((pick i).withMode true).verifier,
      safe b schedule r i ∧ fits (bill b schedule pick r i)) :
    law (uncertified (step b schedule pick) (.inl 0)) ≤ 1 / 2^80 := by
  apply WhirReplayPool.guarded
  filter_upwards with w n
  have early (i : ℕ) (m : i ∈ eligible b schedule pick n w) : i < q := by
    obtain ⟨_,_,win⟩ := (Finset.mem_filter.mp m).2
    exact WhirNonceSelector.early b schedule all win
  by_cases ne : (eligible b schedule pick n w).Nonempty
  · obtain ⟨i,m,r,hr,sub⟩ := cover b schedule pick n w
      (fun i m t ht => (check i (early i m) t ht).1) ne
    exact (Finset.sum_le_sum_of_subset sub).trans (check i (early i m) r hr).2
  · have empty : WhirReplayPool.pool (step b schedule pick) (.inl 0) n w = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨r,hr,out⟩ := (WhirReplayPool.member _ _ _ _ _).mp hc
      obtain ⟨i,hi,eq,h⟩ := (WhirNonceSelector.selected b schedule pick n _ c).mp out
      subst c
      exact ne ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,r,hr,h⟩⟩
    simp [empty,fits]

theorem compact_bill {q : ℕ} (mode : Bool)
    (size : ∀ i < q, WhirCompactSelection.small (pick i) ∧ (pick i).pow18 = mode)
    {i : ℕ} (hi : i < q) (r : Trace)
    (num : (earlier b schedule r i).card ≤ if mode then 17 else 10) :
    ∑ c ∈ bill b schedule pick r i, charge c ≤ 4086 := by
  have each (c : Case) (hc : c ∈ bill b schedule pick r i) :
      charge c ≤ WhirGuardPrice.units mode := by
    have existsIndex : ∃ j < q, pick j = c := by
      rcases Finset.mem_insert.mp hc with eq|m
      · exact ⟨i,hi,eq.symm⟩
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp m
      exact ⟨j,lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hi,eq⟩
    obtain ⟨j,hj,rfl⟩ := existsIndex
    obtain ⟨sm,e⟩ := size j hj
    rw [WhirCompactSelection.charge_small _ sm,e]
  have card : (bill b schedule pick r i).card ≤ (earlier b schedule r i).card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (card.trans (Nat.add_le_add_right num 1))).trans ?_
  cases mode <;> decide

theorem compact {q : ℕ} (all : exhausted schedule q) (mode : Bool)
    (size : ∀ i < q, WhirCompactSelection.small (pick i) ∧ (pick i).pow18 = mode)
    (check : ∀ i < q, ∀ r ∈ logs ((pick i).withMode true).verifier,
      safe b schedule r i ∧ (earlier b schedule r i).card ≤ if mode then 17 else 10) :
    law (uncertified (step b schedule pick) (.inl 0)) ≤ 1 / 2^80 := by
  apply risk b schedule pick all
  intro i hi r hr
  obtain ⟨ok,num⟩ := check i hi r hr
  refine ⟨ok,?_⟩
  exact (compact_bill b schedule pick mode size hi r num).trans (by decide)

theorem cycle_compact (s : WhirJointQueries.Seed) (mode : Bool)
    (size : ∀ i < 2^64, WhirCompactSelection.small (pick i) ∧ (pick i).pow18 = mode)
    (check : ∀ i < 2^64, ∀ r ∈ logs ((pick i).withMode true).verifier,
      safe b (WhirPowRetries.cycle s) r i ∧
      (earlier b (WhirPowRetries.cycle s) r i).card ≤ if mode then 17 else 10) :
    law (uncertified (step b (WhirPowRetries.cycle s) pick) (.inl 0)) ≤ 1 / 2^80 :=
  compact _ _ _ (WhirNonceSelector.wrap s) mode size check

end
end FormalProof4FHE.HasteBoots.WhirNonceOverlap
