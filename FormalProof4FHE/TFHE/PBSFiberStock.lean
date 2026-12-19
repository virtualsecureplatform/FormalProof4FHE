module
public import FormalProof4FHE.TFHE.PBSFiberRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
set_option exponentiation.threshold 1024
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def exposed (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => exposed v os ∨ Layer.wideRead os o.1 v ∨ Layer.wideRead os o.2 v

theorem exposed_bound (os : List Op) :
    (stockLaw rows (n+1)).real {v | exposed v os} ≤ os.length * (1/2^79) := by
  induction os with
  | nil => simp [exposed]
  | cons o os ih =>
    have hr := (measureReal_union_le _ _).trans
      (add_le_add (Layer.read_bound (n := n) rows os o.1) (Layer.read_bound (n := n) rows os o.2))
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih hr).trans ?_))
    · exact fun _ hv => hv
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem paid_or_broke (os : List Op) (v : Batch (n+1)) (hk : ¬ exceptional v.1)
    (hm : Layer.missed bits t v os) (hr : ¬ exposed v os) (hp : ¬ broke bits t os v) :
    Aggregate.accounted48 t bits os v := by
  induction os with
  | nil => exact False.elim hm
  | cons o os ih =>
    have hi := not_not.mp (show ¬ ¬ History.independent _ from hp)
    rw [prior,History.independent] at hi
    rw [exposed] at hr
    have hh := Layer.incident_step bits t os o v ⟨hk,hm⟩
    refine ⟨hk,?_⟩
    rw [Aggregate.covered]
    rcases hh with ⟨_,hm'⟩|he|⟨_,hf⟩
    · exact .inl (ih hm' (not_or.mp hr).1 (not_not.mpr hi.2)).2
    · exact False.elim (hr (.inr he))
    exact .inr ⟨hf,tested_of_pivot _ _ _ _ _ os o hi.2 hi.1⟩

/-- A circuit of any shape and number of inputs. A rank loss can be
charged separately without conditioning on the rates of past successes. -/
theorem via_rank (os : List Op) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      (1/2^44 + 1/2^630 + os.length * (1/2^79) + os.length * (1/2^45)) +
      (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hh := (measureReal_union_le _ _).trans (add_le_add hk (exposed_bound (n := n) rows os))
  have hu := (measureReal_union_le _ _).trans
    (add_le_add hh (Aggregate.accounted48_bound rows t bits os))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hu le_rfl))
  intro v hv
  by_cases hp : broke bits t os v
  · exact .inr hp
  by_cases he : exceptional v.1
  · exact .inl (.inl (.inl he))
  by_cases hr : exposed v os
  · exact .inl (.inl (.inr hr))
  exact .inl (.inr (paid_or_broke bits t os v he hv hr hp))

theorem linked_bound (os : List Op) (h : linked os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79 + 33/2^50) := by
  refine (via_rank bits rows t os).trans
    ((add_le_add_right (rank_bound bits rows t os h hn) _).trans ?_)
  exact le_of_eq (by ring)

theorem used43 (os : List Op) (h : linked os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ os.length * (1/2^43) := by
  cases os with
  | nil => simp [Layer.missed]
  | cons o os =>
    have hg : (1:ℝ) ≤ (o::os).length := by simp
    have hh : (1:ℝ)/2^630 ≤ 1/2^50 := by gcongr <;> norm_num
    exact (linked_bound bits rows t _ h hn).trans (by linarith)

theorem outputs43 (os : List Op) (h : linked os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Layer.outputFailure bits t os)) ≤
      os.length * (1/2^43) :=
  (measureReal_mono fun v hv => Layer.output_missed bits t os v hv).trans
    (used43 bits rows t os h hn)

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
