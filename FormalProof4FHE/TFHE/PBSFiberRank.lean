module
public import FormalProof4FHE.TFHE.PBSFiberReady
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

def linked : List Op → Prop
  | [] => True
  | o::os => (os = [] ∨ readsLast o) ∧ linked os

instance check (os : List Op) : Decidable (linked os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [linked,readsLast]
    exact instDecidableAnd

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def broke (os : List Op) (v : Batch (n+1)) :=
  ¬ History.independent (prior (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os)

def stepLoss (os : List Op) (p o : Op) (v : Batch (n+1)) :=
  lost (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os p o v.2.2

theorem step_bound (os : List Op) (p o : Op) (h : readsLast o) (hn : os.length+1 ≤ 846) :
    (stockLaw rows (n+1)).real (Set.ofPred (stepLoss bits t os p o)) ≤ 1/2^50 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => stepLoss bits t os p o (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact loss_average (secret q) t (Circuit.inputs bits q (m,e)) os p o x h hn

theorem entry_bound (o : Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t [o])) ≤ 1/2^80 := by
  let a := Fin.ofNat (n+1) o.1
  let b := Fin.ofNat (n+1) o.2
  have h : HasLaw (fun v : Batch (n+1) => v.2.1.1) (uniform (MasksIn (n+1)))
      (stockLaw rows (n+1)) :=
    (measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)).hasLaw
  have hp := small_bound a b
  rw [← h.measureReal_eq (p := fun m => smallSum m a b) ((Set.to_countable _).measurableSet)] at hp
  refine (measureReal_mono ?_).trans hp
  intro v hv
  exact inactive_small (secret v.1) v.2.1.1 a b (bits a) (bits b) (v.2.1.2 a) (v.2.1.2 b)
    fun ha => hv ⟨available _ ha,trivial⟩

theorem split_broke (os : List Op) (p o : Op) (v : Batch (n+1))
    (h : broke bits t (o::p::os) v) :
    broke bits t (p::os) v ∨ stepLoss bits t os p o v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hi := not_not.mp (show ¬ ¬ History.independent _ from hn)
  rw [prior,History.independent] at hi
  exact ⟨hi.1,fun hf => h ⟨hf,hi⟩⟩

theorem rank_bound (os : List Op) (h : linked os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ os.length * (1/2^50) := by
  induction os with
  | nil =>
    have hh : Set.ofPred (broke bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hp => hp trivial
    simp [hh]
  | cons o os ih =>
    rw [linked] at h
    rw [List.length_cons] at hn
    cases os with
    | nil => exact (entry_bound bits rows t o).trans (by norm_num)
    | cons p os =>
      rw [List.length_cons] at hn
      have hl := h.1.resolve_left (List.cons_ne_nil _ _)
      have ha := ih h.2 (by rw [List.length_cons];omega)
      refine (measureReal_mono (fun v hv => split_broke bits t os p o v hv)).trans
        ((measureReal_union_le _ _).trans ((add_le_add ha (step_bound bits rows t os p o hl
          (by omega))).trans ?_))
      simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,le_refl]

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
