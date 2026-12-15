module
public import FormalProof4FHE.HasteBoots.WhirCertificateInterval

@[expose] public section
/-! The limiting gap of the finite certificate bounds is exactly
the probability of never returning a case. -/
namespace FormalProof4FHE.HasteBoots.WhirCertificateLimit
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace)
open WhirLifetimeSearch (prefixAt output persists)
open WhirForcedLifetime (uncertified)
open WhirCertificateInterval (failed pending lower remainder failed_mass pending_mass)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S)

def diverge := ⋂ q, pending step start q

def upper (q : ℕ) := lower step start q + remainder step start q

theorem measurable (q : ℕ) : MeasurableSet (pending step start q) := by
  let mark : S ⊕ Case → Finset Trace := fun a => if ∃ s, a = .inl s then {[]} else ∅
  have eq : pending step start q =
      WhirForcedSelection.selected (prefixAt step start q) mark [] := by
    ext w
    change (∃ s, output step start q w = .inl s) ↔ [] ∈ mark (output step start q w)
    unfold mark
    split <;> simp_all
  rw [eq]
  exact WhirForcedSelection.measurable _ _ _

theorem decreasing : Antitone (pending step start) := by
  rintro i j le w ⟨s,h⟩
  cases hi : output step start i w with
  | inl t => exact ⟨t,hi⟩
  | inr c => cases h.symm.trans (persists step start le w hi)

theorem gap :
    (⨅ q, remainder step start q) = law (diverge step start) := by
  unfold diverge
  rw [(decreasing step start).measure_iInter
    (fun q => (measurable step start q).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact iInf_congr fun q => (pending_mass step start q).symm

theorem upper_mass (q : ℕ) :
    upper step start q = law (uncertified step start ∪ pending step start q) := by
  have dis : Disjoint (failed step start q) (pending step start q) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨c,h,_⟩ ⟨s,e⟩
    cases e.symm.trans h
  have eq : failed step start q ∪ pending step start q =
      uncertified step start ∪ pending step start q := by
    rw [WhirCertificateEvent.exact_event]
    refine Set.Subset.antisymm (Set.union_subset_union ?_ (Set.Subset.refl _)) ?_
    · rintro w ⟨c,h,m⟩
      exact ⟨q,c,h,m⟩
    exact Set.union_subset (WhirCertificateInterval.cover step start q) Set.subset_union_right
  rw [← eq,measure_union dis (measurable step start q),failed_mass,pending_mass,upper]

theorem nested : Antitone (upper step start) := by
  intro i j le
  rw [upper_mass,upper_mass]
  exact measure_mono (Set.union_subset_union (Set.Subset.refl _) (decreasing step start le))

theorem limit :
    (⨅ q, upper step start q) = law (uncertified step start) + law (diverge step start) := by
  apply le_antisymm
  · rw [← gap,ENNReal.add_iInf]
    exact iInf_mono fun q => add_le_add (WhirCertificateInterval.interval step start q).1 le_rfl
  have dis : Disjoint (uncertified step start) (diverge step start) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨q,c,h,_⟩ wait
    obtain ⟨s,e⟩ := Set.mem_iInter.mp wait q
    cases e.symm.trans h
  rw [← measure_union dis (MeasurableSet.iInter (measurable step start))]
  refine le_iInf fun q => ?_
  rw [upper_mass]
  exact measure_mono (Set.union_subset_union (Set.Subset.refl _) (Set.iInter_subset _ q))

theorem strict (b : ENNReal) :
    (∃ q, upper step start q < b) ↔
    law (uncertified step start) + law (diverge step start) < b := by
  rw [← limit,iInf_lt_iff]

theorem refute (b : ENNReal) :
    b < law (uncertified step start) ↔ ∃ q, b < lower step start q := by
  rw [WhirCertificateInterval.exact,lt_iSup_iff]

end
end FormalProof4FHE.HasteBoots.WhirCertificateLimit
