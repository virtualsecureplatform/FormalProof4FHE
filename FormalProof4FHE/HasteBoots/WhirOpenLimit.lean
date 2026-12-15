module
public import FormalProof4FHE.HasteBoots.WhirOpenLogs

@[expose] public section
/-! Only nonreturning paths that keep visiting new states contribute
to the limiting gap. No global bound on the number of states is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirOpenLimit
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirLifetimeSearch (output persists)
open WhirCertificateInterval (lower)
open WhirOpenLogs (width measurable mass)
open WhirOpenPath (openAt)
open WhirForcedLifetime (uncertified)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S)

def escape : Set World := {w | Function.Injective (fun i => output step start i w)}

theorem never {w : World} (h : w ∈ escape step start) (q : ℕ) :
    ∃ s, output step start q w = .inl s := by
  cases e : output step start q w with
  | inl s => exact ⟨s,rfl⟩
  | inr c =>
    have eq : q + 1 = q := h ((persists step start (Nat.le_succ q) w e).trans e.symm)
    omega

theorem intersection : escape step start = ⋂ q, openAt step start q := by
  ext w
  rw [Set.mem_iInter]
  constructor
  · intro h q
    exact ⟨never step start h q,fun _ _ eq => Fin.ext (h eq)⟩
  · intro h i j eq
    have inj := (h (max i j)).2
    exact congrArg (@Fin.val (max i j + 1))
      (inj (a₁ := ⟨i,by omega⟩) (a₂ := ⟨j,by omega⟩) eq)

theorem gap : (⨅ q, width step start q) = law (escape step start) := by
  rw [intersection,(WhirOpenPath.decreasing step start).measure_iInter
    (fun q => (measurable step start q).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact iInf_congr fun q => (mass step start q).symm

def upper (q : ℕ) := lower step start q + width step start q

theorem upper_mass (q : ℕ) :
    upper step start q = law (uncertified step start ∪ openAt step start q) := by
  have dis : Disjoint (WhirCertificateInterval.failed step start q) (openAt step start q) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨c,h,_⟩ ⟨⟨s,e⟩,_⟩
    cases e.symm.trans h
  have eq : WhirCertificateInterval.failed step start q ∪ openAt step start q =
      uncertified step start ∪ openAt step start q := by
    refine Set.Subset.antisymm (Set.union_subset_union ?_ (Set.Subset.refl _))
      (Set.union_subset (WhirOpenPath.cover step start q) Set.subset_union_right)
    rw [WhirCertificateEvent.exact_event]
    rintro w ⟨c,h,m⟩
    exact ⟨q,c,h,m⟩
  rw [← eq,measure_union dis (measurable step start q),WhirCertificateInterval.failed_mass,mass,upper]

theorem nested : Antitone (upper step start) := by
  intro i j le
  rw [upper_mass,upper_mass]
  exact measure_mono (Set.union_subset_union (Set.Subset.refl _) (WhirOpenPath.decreasing step start le))

theorem limit :
    (⨅ q, upper step start q) = law (uncertified step start) + law (escape step start) := by
  apply le_antisymm
  · rw [← gap,ENNReal.add_iInf]
    exact iInf_mono fun q => add_le_add (WhirCertificateInterval.interval step start q).1 le_rfl
  have dis : Disjoint (uncertified step start) (escape step start) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨q,c,h,_⟩ wait
    obtain ⟨s,e⟩ := never step start wait q
    cases e.symm.trans h
  have meas : MeasurableSet (escape step start) := by
    rw [intersection]
    exact MeasurableSet.iInter (measurable step start)
  rw [← measure_union dis meas,intersection]
  refine le_iInf fun q => ?_
  rw [upper_mass]
  exact measure_mono (Set.union_subset_union (Set.Subset.refl _) (Set.iInter_subset _ q))

theorem local_finite
    (small : ∀ᵐ w ∂law, (Set.range (fun i => output step start i w)).Finite) :
    (⨅ q, upper step start q) = law (uncertified step start) := by
  have null : law (escape step start) = 0 := by
    have avoid : ∀ᵐ w ∂law, w ∉ escape step start :=
      small.mono fun _ fin inj => Set.infinite_range_of_injective inj fin
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp avoid
  rw [limit,null,add_zero]

end
end FormalProof4FHE.HasteBoots.WhirOpenLimit
