module
public import FormalProof4FHE.TFHE.PBSLayerRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def incident (os : List Op) (v : Batch (n+1)) := ¬ exceptional v.1 ∧ missed bits t v os

theorem incident_step (os : List Op) (o : Op) (v : Batch (n+1))
    (h : incident bits t (o::os) v) :
    incident bits t os v ∨ (wideRead os o.1 v ∨ wideRead os o.2 v) ∨ failedHere bits t os o v := by
  by_cases hp : missed bits t v os
  · exact .inl ⟨h.1,hp⟩
  right
  apply or_iff_not_imp_left.mpr
  intro hn
  have ha := read_ok bits t v os hp o.1 (not_or.mp hn).1
  have hb := read_ok bits t v os hp o.2 (not_or.mp hn).2
  have hc := h.2
  rw [missed] at hc
  exact ⟨h.1,Aggregate.weaken _ ha,Aggregate.weaken _ hb,
    ((hc.resolve_left hp).resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb)⟩

theorem incident_bound (os : List Op) (h : twoLayers os) :
    (stockLaw rows (n+1)).real (Set.ofPred (incident bits t os)) ≤
      os.length * (1/2^79 + 81/2^51) := by
  induction os with
  | nil =>
    have hh : Set.ofPred (incident bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hp => hp.2
    simp [hh]
  | cons o os ih =>
    rw [twoLayers] at h
    have hr := (measureReal_union_le _ _).trans
      (add_le_add (read_bound (n := n) rows os o.1) (read_bound (n := n) rows os o.2))
    have hs := (measureReal_union_le _ _).trans (add_le_add hr (here bits rows t os o h.2))
    refine (measureReal_mono fun v hv => incident_step bits t os o v hv).trans
      ((measureReal_union_le _ _).trans ((add_le_add (ih h.1) hs).trans ?_))
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

/-- No restriction on the number of primary inputs. Includes **every**
read and every output, including unused gate outputs. -/
theorem used (os : List Op) (h : twoLayers os) :
    (stockLaw rows (n+1)).real {v | missed bits t v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79 + 81/2^51) := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hk (incident_bound bits rows t os h)))
  exact fun v hv => or_iff_not_imp_left.mpr fun hn => ⟨hn,hv⟩

set_option exponentiation.threshold 1024 in
theorem used_counted (os : List Op) (h : twoLayers os) :
    (stockLaw rows (n+1)).real {v | missed bits t v os} ≤ (65 + 41*(os.length:ℝ))/2^50 := by
  have hh : (1:ℝ)/2^630 ≤ 1/2^50 := by gcongr <;> norm_num
  exact (used bits rows t os h).trans (by linarith [Nat.cast_nonneg (α := ℝ) os.length])

theorem used43 (os : List Op) (h : twoLayers os) :
    (stockLaw rows (n+1)).real {v | missed bits t v os} ≤ os.length * (1/2^43) := by
  cases os with
  | nil => simp [missed]
  | cons o os =>
    have hg : (1:ℝ) ≤ (o::os).length := by simp
    exact (used_counted bits rows t _ h).trans (by linarith)

theorem used40 (os : List Op) (h : twoLayers os) :
    (stockLaw rows (n+1)).real {v | missed bits t v os} ≤ os.length * (1/2^40) :=
  (used43 bits rows t os h).trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

theorem used23 (os : List Op) (h : twoLayers os) (hg : os.length ≤ 23) :
    (stockLaw rows (n+1)).real {v | missed bits t v os} ≤ 1/2^40 := by
  have ht : (os.length:ℝ) ≤ 23 := by exact_mod_cast hg
  exact (used_counted bits rows t os h).trans (by linarith)

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
