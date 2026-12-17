module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamContactLaw

@[expose] public section
/-! Charge each newly successful audit to the first preparation response that changes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamContactCharge
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitRequest (check falseClaim forged allPaths)
open WhirHonestStreamSplitPool (failures possible weight)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamSplitBias (selects probability)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamContactBase (mass losing reserve mono)
variable {X : Type} (p : Program X) (route : X → Request)

open WhirHonestStreamContactLaw (gain replayed active residual)
open WhirSharedMachine (view)
open ObservationReplay (coordinates)

def changes (w : World) (t : Trace) (o : Observation) : Prop :=
  ∃ c ∈ coordinates (view o), c ∈ seen t ∧ w c ≠ tape t c

theorem contact (w : World) (t : Trace) (m : t ∈ gain p route w) :
    ∃ o ∈ path p w, changes w t o := by
  obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp m
  have h := (Finset.mem_filter.mp mem).2
  by_contra! clear
  have same : force t w ∈ cell (path p w) := by
    intro c hc
    have orig := (on_path p _ (member p w) w).mpr rfl c hc
    unfold force
    split
    next yes =>
      obtain ⟨o,m,ho⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      have eq : w c = tape t c := by
        by_contra ne
        exact clear a ha ⟨c,ho,yes,ne⟩
      exact eq.symm.trans orig
    · exact orig
  apply no
  have eq := fixed p _ (member p w) _ same
  rw [WhirLifetimeSearch.value] at eq
  unfold active value at h
  rw [eq] at h
  exact h

def first (w : World) (t : Trace) := (path p w).findIdx (fun o => decide (changes w t o))

theorem before (w : World) (t : Trace) (h : t ∈ gain p route w) :
    first p w t < cost p w := by
  obtain ⟨o,m,yes⟩ := contact p route w t h
  exact List.findIdx_lt_length.mpr ⟨o,m,decide_eq_true yes⟩

def bucket (w : World) (j : ℕ) := (gain p route w).filter (fun t => first p w t = j)

theorem partition (w : World) :
    mass (gain p route w) = ∑ j ∈ Finset.range (cost p w), mass (bucket p route w j) := by
  simp only [mass,bucket,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single_of_mem (first p w t) (Finset.mem_range.mpr (before p route w t ht))]
  · simp
  · intro j _ ne
    exact ite_eq_right (Ne.symm ne)

theorem charge :
    law (forged p route) ≤ 1 / 2^81 +
      ∫⁻ w, ∑ j ∈ Finset.range (cost p w), mass (bucket p route w j) ∂law := by
  rw [← funext (partition p route)]
  exact residual p route

theorem bounded (q : ℕ) (rate : ENNReal) (cap : ∀ w, cost p w ≤ q)
    (localRisk : ∀ w j, j < cost p w → mass (bucket p route w j) ≤ rate) :
    law (forged p route) ≤ 1 / 2^81 + q * rate := by
  refine (charge p route).trans (add_le_add le_rfl ?_)
  have h (w : World) : ∑ j ∈ Finset.range (cost p w), mass (bucket p route w j) ≤ q * rate := by
    refine (Finset.sum_le_sum (s := Finset.range (cost p w)) (fun j hj =>
      localRisk w j (Finset.mem_range.mp hj))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (cap w)) _
  simpa using lintegral_mono (μ := law) h

theorem eighty (cap : ∀ w, cost p w ≤ 2^42)
    (localRisk : ∀ w j, j < cost p w → mass (bucket p route w j) ≤ 1 / 2^123) :
    law (forged p route) ≤ 1 / 2^80 := by
  refine (bounded p route _ _ cap localRisk).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamContactCharge
