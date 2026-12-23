module
public import FormalProof4FHE.TFHE.PBSAdaptiveSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

def dormancy :=
  ¬ enabled t reuse i j k l v ∧
    (switch3 t reuse i j k l v ∨ issue (path3 t reuse i j k l v) v.1.2.1 ∨
      brLarge t reuse i j k l v)

theorem split_adaptive (h : unaccounted t reuse i j k l v) :
    (¬ ActiveKey (setup v.1.1) ∨ brEvent t reuse i j k l v) ∨
      (ksLarge t reuse i j k l v ∨ dormancy t reuse i j k l v) := by
  by_cases ha : ActiveKey (setup v.1.1)
  · have hd (he : enabled t reuse i j k l v) :
        ¬ (switch3 t reuse i j k l v ∨ issue (path3 t reuse i j k l v) v.1.2.1) :=
      fun hu => h.2.2 ⟨h.2.1,he,hu⟩
    by_cases hu : switch3 t reuse i j k l v ∨ issue (path3 t reuse i j k l v) v.1.2.1
    · exact Or.inr (Or.inr ⟨fun he => hd he hu,hu.imp_right Or.inl⟩)
    obtain ⟨hs,hg⟩ := not_or.mp hu
    by_cases hn : window3 t reuse i j k l v
    · have hb := rotation_needed t reuse i j k l v h hg hn
      by_cases he : enabled t reuse i j k l v
      · refine Or.inl (Or.inr ⟨he,hn,?_,hb⟩)
        rintro (hm|hc)
        · exact hg (Or.inr (Or.inl hm))
        · have hh : ActiveKey (path3 t reuse i j k l v).s := by
            obtain ⟨u,hu⟩ := ha
            exact ⟨u,hu⟩
          exact hg (Or.inr (Or.inr ⟨hh,hc⟩))
      exact Or.inr (Or.inr ⟨he,Or.inr (Or.inr hb)⟩)
    exact Or.inr (Or.inl (switch_needed t reuse i j k l v h hs hn))
  exact Or.inl (Or.inl ha)

variable (rows : RowLaws stock)
set_option exponentiation.threshold 640 in
theorem zero_bound :
    (law rows).real {w | ¬ ActiveKey (setup w.1.1)} ≤ 1/2^630 := by
  have hu : MeasurePreserving Prod.fst (uniform Base) (uniform BinaryKey) := by
    rw [uniform_prod]
    exact measurePreserving_fst
  have hl := (hu.comp (measurePreserving_fst.comp (gateLaw rows false))).hasLaw
  let zero : BinaryKey := fun _ => false
  have hp : (uniform BinaryKey).real {zero} = 1/2^630 := by
    rw [measureReal_def,uniform_singleton]
    have hc : Fintype.card BinaryKey = 2^630 := by
      unfold BinaryKey RoundIdx
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
    rw [hc, ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat,one_div]
  conv_rhs => rw [← hp]; change (uniform BinaryKey).real {y | y ∈ ({zero} : Set BinaryKey)}
  rw [← hl.measureReal_eq (p := fun y => y ∈ ({zero} : Set BinaryKey)) (measurableSet_singleton _)]
  refine measureReal_mono ?_
  intro w hw
  change w.1.1.1.1 = zero
  funext a
  by_contra hn
  have ht : w.1.1.1.1 a = true := Bool.eq_true_of_not_eq_false hn
  apply hw
  refine ⟨front admissible a,?_⟩
  rw [Setup.highKey,dite_eq_left (show (front admissible a).val < copied stock from a.isLt)]
  change |selector (w.1.1.1.1 a)| = 1
  rw [ht]
  decide

def remaining :=
  (law rows).real {w | ksLarge t reuse i j k l w ∨ dormancy t reuse i j k l w}

theorem adaptive_parent :
    (law rows).real (Set.ofPred (parentFail t reuse i j k l)) ≤
      6655/2^53 + 1/2^630 + remaining t reuse i j k l rows := by
  refine (parent_bound t reuse i j k l rows).trans ?_
  have hb : balance t reuse i j k l rows ≤
      (1/2^630 + 511/2^52) + remaining t reuse i j k l rows := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (zero_bound rows)
        (br_bound t reuse i j k l rows))) (le_refl _)))
    exact fun w h => split_adaptive t reuse i j k l w h
  exact (add_le_add_right hb _).trans (by rw [← add_assoc]; exact add_le_add_left (by rw [add_comm (1/2^630 : ℝ),← add_assoc]; exact add_le_add_left (by norm_num) _) _)
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
