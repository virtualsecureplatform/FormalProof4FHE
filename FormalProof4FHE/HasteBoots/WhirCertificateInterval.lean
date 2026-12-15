module
public import FormalProof4FHE.HasteBoots.WhirCertificateEvent

@[expose] public section
/-! Finite lower and upper bounds on the lifetime probability of
uncertified acceptance. Unfinished paths contribute only to the upper
bound. The lower bounds converge even for nonterminating selectors. -/
namespace FormalProof4FHE.HasteBoots.WhirCertificateInterval
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace record chosen seen fixed)
open WhirPreludeCases (logs tape)
open WhirLifetimeSearch (prefixAt output persists)
open WhirForcedLifetime (uncertified missed joint)
open WhirCompactSelection (event)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

def compatible (l r : Trace) := ∀ i ∈ seen l ∩ seen r, tape l i = tape r i

def weight (l r : Trace) : ENNReal :=
  if compatible l r then (256 : ENNReal)⁻¹ ^ (seen l ∪ seen r).card else 0

theorem pair (l r : Trace) : law (cell l ∩ cell r) = weight l r := by
  have iff : (cell l ∩ cell r).Nonempty ↔ compatible l r := by
    constructor
    · rintro ⟨w,hl,hr⟩ i hi
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
      exact (hl i a).symm.trans (hr i b)
    · intro ok
      exact ⟨WhirSelectionBias.force r (tape l),
        (WhirReplayPool.matched _ _ _).mpr ⟨ok,fun _ _ => rfl⟩,
        WhirSelectionBias.force_mem _ _⟩
  rw [WhirLogSelection.joint,iff,weight]

theorem branch (l : Trace) (c : Case) :
    law (cell l ∩ event c) = ∑ r ∈ joint c, weight l r := by
  have meas : MeasurableSet (cell l) := assignment_measurable _ _
  unfold event joint
  rw [Set.inter_comm,← Measure.restrict_apply' meas,Case.mass]
  apply Finset.sum_congr rfl
  intro r _
  rw [Measure.restrict_apply' meas,Set.inter_comm,pair]

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S) (q : ℕ)

def failed : Set World := {w | ∃ c, output step start q w = .inr c ∧ w ∈ event c}

def pending : Set World := {w | ∃ s, output step start q w = .inl s}

def lower : ENNReal :=
  ∑ l ∈ logs (record (prefixAt step start q)),
    match chosen (prefixAt step start q) l with
    | .inl _ => 0
    | .inr c => ∑ r ∈ joint c, weight l r

def remainder : ENNReal :=
  ∑ l ∈ logs (record (prefixAt step start q)),
    match chosen (prefixAt step start q) l with
    | .inl _ => (256 : ENNReal)⁻¹ ^ (seen l).card
    | .inr _ => 0

theorem failed_mass : law (failed step start q) = lower step start q := by
  rw [WhirAdaptiveSearch.partition (prefixAt step start q),lower]
  apply Finset.sum_congr rfl
  intro l hl
  have eq (w : World) (hw : w ∈ cell l) :
      output step start q w = chosen (prefixAt step start q) l := fixed _ _ hl _ hw
  cases h : chosen (prefixAt step start q) l with
  | inl s =>
    have empty : cell l ∩ failed step start q = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,c,hc,_⟩
      simp [eq w hw,h] at hc
    rw [empty,measure_empty]
  | inr c =>
    have same : cell l ∩ failed step start q = cell l ∩ event c := by
      ext w
      simp only [Set.mem_inter_iff]
      apply and_congr_right
      intro hw
      simp [failed,eq w hw,h]
    rw [same,branch]

theorem pending_mass : law (pending step start q) = remainder step start q := by
  rw [WhirAdaptiveSearch.partition (prefixAt step start q),remainder]
  apply Finset.sum_congr rfl
  intro l hl
  have eq (w : World) (hw : w ∈ cell l) :
      output step start q w = chosen (prefixAt step start q) l := fixed _ _ hl _ hw
  cases h : chosen (prefixAt step start q) l with
  | inl s =>
    have sub : cell l ⊆ pending step start q := fun w hw => ⟨s,(eq w hw).trans h⟩
    rw [Set.inter_eq_self_of_subset_left sub,cell,assignment_mass]
    rfl
  | inr c =>
    have empty : cell l ∩ pending step start q = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,s,hs⟩
      simp [eq w hw,h] at hs
    rw [empty,measure_empty]

theorem exact :
    law (uncertified step start) = ⨆ n, lower step start n := by
  have mono : Monotone (failed step start) := by
    rintro i j le w ⟨c,h,m⟩
    exact ⟨c,persists step start le w h,m⟩
  have union : missed step start = ⋃ n, failed step start n := by
    ext w
    simp only [missed,failed,Set.mem_iUnion,Set.mem_ofPred_eq]
  rw [WhirCertificateEvent.exact_event,union,mono.measure_iUnion]
  exact iSup_congr (failed_mass step start)

theorem cover : missed step start ⊆ failed step start q ∪ pending step start q := by
  rintro w ⟨n,c,h,m⟩
  rcases le_total n q with le|le
  · exact Or.inl ⟨c,persists step start le w h,m⟩
  cases hq : output step start q w with
  | inl s => exact Or.inr ⟨s,hq⟩
  | inr d =>
    have eq := (persists step start le w hq).symm.trans h
    exact Or.inl ⟨c,hq.trans eq,m⟩

theorem interval :
    lower step start q ≤ law (uncertified step start) ∧
    law (uncertified step start) ≤ lower step start q + remainder step start q := by
  constructor
  · rw [exact]
    exact le_iSup _ q
  rw [WhirCertificateEvent.exact_event,← failed_mass,← pending_mass]
  exact (measure_mono (cover step start q)).trans (measure_union_le _ _)

theorem budget (b : ENNReal) :
    law (uncertified step start) ≤ b ↔ ∀ n, lower step start n ≤ b := by
  rw [exact,iSup_le_iff]

theorem finite_risk (b : ENNReal) (ok : lower step start q + remainder step start q ≤ b) :
    law (uncertified step start) ≤ b :=
  (interval step start q).2.trans ok

end
end FormalProof4FHE.HasteBoots.WhirCertificateInterval
