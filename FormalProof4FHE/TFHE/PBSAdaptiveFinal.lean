module
public import FormalProof4FHE.TFHE.PBSAdaptiveIdle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

def tails :=
  (¬ ActiveKey (setup v.1.1) ∨ brEvent t reuse i j k l v) ∨
    (ksEvent t reuse i j k l margin v ∨ simultaneous t reuse i j k l v)

theorem classify (h : unaccounted t reuse i j k l v) :
    tails t reuse i j k l v ∨ dormancy t reuse i j k l v := by
  by_cases he : enabled t reuse i j k l v
  · left
    have hd : ¬ (switch3 t reuse i j k l v ∨ issue (path3 t reuse i j k l v) v.1.2.1) :=
      fun hu => h.2.2 ⟨h.2.1,he,hu⟩
    obtain ⟨hs,hg⟩ := not_or.mp hd
    by_cases hn : window3 t reuse i j k l v
    · left
      apply or_iff_not_imp_left.mpr
      intro ha
      refine ⟨he,hn,?_,rotation_needed t reuse i j k l v h hg hn⟩
      rintro (hm|hc)
      · exact hg (Or.inr (Or.inl hm))
      · obtain ⟨u,hu⟩ := not_not.mp ha
        exact hg (Or.inr (Or.inr ⟨⟨u,hu⟩,hc⟩))
    right
    by_cases hm : mid (setup v.1.1) (picked t reuse i j k l v)
    · obtain ⟨_,hk⟩ := switch_needed t reuse i j k l v h hs hn
      exact Or.inr ⟨he,hm,hk⟩
    exact Or.inl (severe_needed t reuse i j k l v h hm hn)
  rcases split_adaptive t reuse i j k l v h with ha | hk | hd
  · exact Or.inl (Or.inl ha)
  · exact (no_idle_ks t reuse i j k l v he hk).elim
  exact Or.inr hd

variable (rows : RowLaws stock)

theorem tails_bound :
    (law rows).real (Set.ofPred (tails t reuse i j k l)) ≤ 1182/2^53 + 1/2^630 := by
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (zero_bound rows)
      (br_bound t reuse i j k l rows)))
    ((measureReal_union_le _ _).trans (add_le_add (severe t reuse i j k l rows)
      (moderate t reuse i j k l rows)))).trans ?_)
  generalize (1:ℝ)/2^630 = z
  linarith

def charged :=
  (¬ FitsKey joint (setup v.1.1) ∨ paid t reuse i j k l v) ∨ tails t reuse i j k l v

theorem charged_bound :
    (law rows).real (Set.ofPred (charged t reuse i j k l)) ≤ 6815/2^53 + 1/2^630 := by
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (weight_bound rows)
      (paid_bound t reuse i j k l rows))) (tails_bound t reuse i j k l rows)).trans ?_)
  generalize (1:ℝ)/2^630 = z
  linarith

theorem account (h : parentFail t reuse i j k l v) :
    charged t reuse i j k l v ∨ dormancy t reuse i j k l v := by
  by_cases hk : FitsKey joint (setup v.1.1)
  · by_cases hp : paid t reuse i j k l v
    · exact Or.inl (Or.inl (Or.inr hp))
    exact (classify t reuse i j k l v ⟨h,hk,hp⟩).imp_left Or.inr
  exact Or.inl (Or.inl (Or.inl hk))

/-- Joint probability, without conditioning on a nonzero digit. -/
theorem enabled_bound :
    (law rows).real {w | parentFail t reuse i j k l w ∧ enabled t reuse i j k l w} ≤
      6815/2^53 + 1/2^630 := by
  refine (measureReal_mono ?_).trans (charged_bound t reuse i j k l rows)
  rintro w ⟨hf,he⟩
  exact (account t reuse i j k l w hf).resolve_right fun hd => hd.1 he

theorem enabled40 :
    (law rows).real {w | parentFail t reuse i j k l w ∧ enabled t reuse i j k l w} ≤ 1/2^40 := by
  have h : (1:ℝ)/2^630 ≤ 1/2^53 := by gcongr <;> norm_num
  exact (enabled_bound t reuse i j k l rows).trans ((add_le_add_right h _).trans (by norm_num))

theorem parent_residual :
    (law rows).real (Set.ofPred (parentFail t reuse i j k l)) ≤
      6815/2^53 + 1/2^630 + (law rows).real (Set.ofPred (dormancy t reuse i j k l)) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (charged_bound t reuse i j k l rows) (le_refl _)))
  exact fun w h => account t reuse i j k l w h
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
