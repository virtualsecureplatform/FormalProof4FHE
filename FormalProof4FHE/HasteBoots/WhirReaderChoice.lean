module
public import FormalProof4FHE.HasteBoots.WhirMainObserved
public import FormalProof4FHE.HasteBoots.WhirPacketMass

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirReaderChoice
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirPacketMass (weight logs logOf present mass)
open WhirMainReconstruct (Caches)
open scoped Classical
noncomputable section

abbrev Plan := Caches × Caches

def empty : Caches := ⟨fun _ _ => none,fun _ _ => none,fun _ _ => none⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (miss : Plan → Set World)

/-- Charge a whole log if any execution producing it misses. No
measurability or replay hypothesis is needed on the miss predicate. -/
def failed (p : Plan) :=
  (logs step start q).filter fun l => ∃ w ∈ miss p, logOf step start q w = l

def cost (p : Plan) := ∑ l ∈ failed step start q miss p, weight l

theorem bound (p : Plan) : law (miss p) ≤ cost step start q miss p := by
  let s := {w | logOf step start q w ∈ failed step start q miss p}
  have sub : miss p ⊆ s :=
    fun w hw => Finset.mem_filter.mpr ⟨present step start q w,w,hw,rfl⟩
  refine (measure_mono sub).trans ?_
  rw [mass step start q s (by
    intro u v eq h
    change logOf step start q v ∈ failed step start q miss p
    rw [show logOf step start q v = logOf step start q u from congrArg Prod.snd eq.symm]
    exact h)]
  unfold cost
  apply Finset.sum_le_sum_of_subset
  intro l h
  simp only [Finset.mem_filter] at h
  obtain ⟨hl,h⟩ := h
  change logOf step start q (WhirPreludeCases.tape l) ∈ failed step start q miss p at h
  rwa [(Finset.mem_filter.mp hl).2] at h

theorem attained : ∃ p, ∀ r, cost step start q miss p ≤ cost step start q miss r := by
  let sets := (logs step start q).powerset.filter fun s => ∃ p, failed step start q miss p = s
  have mem (p : Plan) : failed step start q miss p ∈ sets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),p,rfl⟩
  obtain ⟨s,hs,least⟩ := Finset.exists_min_image sets (fun s => ∑ l ∈ s, weight l)
    ⟨_,mem (empty,empty)⟩
  obtain ⟨p,rfl⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨p,fun r => least _ (mem r)⟩

def choose := (attained step start q miss).choose
def risk := cost step start q miss (choose step start q miss)

theorem optimal (p : Plan) : risk step start q miss ≤ cost step start q miss p :=
  (attained step start q miss).choose_spec p

theorem zero {p : Plan} (covered : miss p = ∅) : risk step start q miss = 0 := by
  refine le_antisymm ((optimal step start q miss p).trans ?_) bot_le
  simp [cost,failed,covered]

theorem zero_iff :
    risk step start q miss = 0 ↔ ∃ p, miss p = ∅ := by
  refine ⟨fun eq => ⟨choose step start q miss,?_⟩,fun ⟨p,h⟩ => zero step start q miss h⟩
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  let p := choose step start q miss
  have mem : logOf step start q w ∈ failed step start q miss p :=
    Finset.mem_filter.mpr ⟨present step start q w,w,hw,rfl⟩
  have le : weight (logOf step start q w) ≤ risk step start q miss :=
    Finset.single_le_sum (f := weight) (fun _ _ => bot_le) mem
  rw [eq] at le
  have pos : 0 < weight (logOf step start q w) := by
    unfold weight
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  exact pos.not_ge le

end
end FormalProof4FHE.HasteBoots.WhirReaderChoice
