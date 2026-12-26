module
public import FormalProof4FHE.HasteBoots.WhirMultiRegistration
public import FormalProof4FHE.HasteBoots.WhirMultiDomains

@[expose] public section
/-! Integrate a uniform bound over a shared setup. The failure predicates
may contain arbitrary strategy code, so use measurable majorants fiberwise. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiAverage
open InputIndexedOracle MeasureTheory
open WhirMultiObserve (Seen branch)
open WhirMultiDomains (tapes transfer)
open scoped Classical
noncomputable section

theorem mix {P : Type} [Countable P] (reg : World → P) (seen : Seen reg)
    (E : P → Set World) (b : ENNReal) (bound : ∀ p, law (E p) ≤ b) :
    law {w | (tapes w).2 ∈ E (reg (tapes w).1)} ≤ b := by
  let F := {z : World × World | z.2 ∈ toMeasurable law (E (reg z.1))}
  have meas : MeasurableSet F := by
    refine branch (f := fun z : World × World => reg z.1) (fun p => measurable_fst (seen p))
      (fun p z => z.2 ∈ toMeasurable law (E p)) ?_
    intro p
    exact measurable_snd (measurableSet_toMeasurable law (E p))
  refine (measure_mono ?_).trans ((transfer F).trans ?_)
  · exact fun w h => subset_toMeasurable law (E (reg (tapes w).1)) h
  rw [Measure.prod_apply meas]
  refine (lintegral_mono (g := fun _ => b) ?_).trans (by simp)
  intro u
  change law (toMeasurable law (E (reg u))) ≤ b
  rw [measure_toMeasurable]
  exact bound _

theorem setup (E : Set World) :
    law {w | (tapes w).1 ∈ E} ≤ law E := by
  refine (measure_mono ?_).trans ((transfer (E ×ˢ Set.univ)).trans ?_)
  · exact fun _ h => ⟨h,Set.mem_univ _⟩
  rw [Measure.prod_prod,measure_univ,mul_one]

theorem family (N : ℕ) (E : Fin N → Set World) (b : ENNReal)
    (bound : ∀ i, law (E i) ≤ b) :
    law {w | ∃ i, w ∈ E i} ≤ (N : ENNReal) * b := by
  rw [show {w | ∃ i, w ∈ E i} = ⋃ i, E i by ext; simp]
  refine (measure_iUnion_fintype_le law E).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

end
end FormalProof4FHE.HasteBoots.WhirMultiAverage
