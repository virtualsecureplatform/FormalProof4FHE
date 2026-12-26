module
public import FormalProof4FHE.TFHE.PBSAggregateCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

variable (c : Certificate) (s : Setup stock) (t : Twiddles) (r : RowWords)
  (a b : Tree) (i j : Bool)
def possibleNear (v : Vector) (U : RingTape) :=
  ∃ k, issue c.rounding (reference s v (offsets i j s v k) (keyErrors r) t) U

theorem near_bound (v : Vector) (hk : FitsKey c.limits s) (ha : ActiveKey s) :
    (𝔼 U, flag (possibleNear c s t r i j v U)) ≤ 511*(2/2^c.projectionBits + 9/2^63) := by
  have h := Circuit.Four.sum_bound (fun (k : Fin 511) U =>
    issue c.rounding (reference s v (offsets i j s v k) (keyErrors r) t) U)
    (fun k => fixed_issue c s t r v (offsets i j s v k) hk ha)
  rw [Fintype.card_fin,Nat.cast_ofNat] at h
  exact h

theorem gadget_here (hk : FitsKey c.limits s) (ha : ActiveKey s) :
    (𝔼 U, 𝔼 V, flag (Free (record (withRing s U) t r a b V) ∧
      inWindow s t U r a b i j V ∧ issue c.rounding (current s t r a b U V) U)) ≤ 511*(2/2^c.projectionBits + 9/2^63) := by
  refine le_trans (b := 𝔼 U, 𝔼 v, flag (possibleNear c s t r i j v U)) ?_ ?_
  · apply Finset.expect_le_expect
    intro U _
    refine le_trans ?_ (dominate (withRing s U) t r a b
      (fun v => flag (possibleNear c s t r i j v U)) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro V _
    by_cases hf : Free (record (withRing s U) t r a b V)
    · rw [flag_true hf,one_mul]
      apply Dormant.monoFlag
      rintro ⟨_,hn,hg⟩
      have hp := realized s t r a b U V
      obtain ⟨k,he⟩ := near_cell s t r i j hp hn
      let v := observed (withRing s U) t r a b V
      let d := offsets i j s v k
      have hc : cell (current s t r a b U V) = cell (reference s v d (keyErrors r) t) :=
        he.trans (pilot_cell s v d (keyErrors r) t rfl).symm
      exact ⟨k,(issue_eq s t U c.rounding r hp (ref_repr s t r v d) hc).1.mp hg⟩
    rw [flag_false hf,zero_mul,flag_false (fun h => hf h.1)]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => near_bound c s t r i j v hk ha

variable (rows : RowLaws stock)
def roundingHere (R : RingTape) (x : RowWords) (W : SwitchMasks) :=
  largeSwitch (withRing s R) t x a b W ∨
    (inWindow s t R x a b i j W ∧ issue c.rounding (current s t x a b R W) R)

theorem rounding_free (hk : FitsKey c.limits s) (ha : ActiveKey s) :
    (law rows).real {w | Free (record (withRing s w.1) t w.2.2 a b w.2.1) ∧
      roundingHere c s t a b i j w.1 w.2.2 w.2.1} ≤ 1/2^53 + 511*(2/2^c.projectionBits + 9/2^63) := by
  have hp := measurePreserving_prodAssoc (uniform RingTape) (uniform SwitchMasks) (rowDist rows)
  let f := fun w : Sample => Free (record (withRing s w.1) t w.2.2 a b w.2.1) ∧
      roundingHere c s t a b i j w.1 w.2.2 w.2.1
  unfold law dist
  rw [← hp.hasLaw.measureReal_eq (p := f) ((Set.to_countable _).measurableSet)]
  rw [← uniform_prod]
  have hs : MeasurePreserving Prod.swap ((rowDist rows).prod (uniform (RingTape × SwitchMasks)))
      ((uniform (RingTape × SwitchMasks)).prod (rowDist rows)) := Measure.measurePreserving_swap
  rw [← hs.hasLaw.measureReal_eq (p := fun w => f (MeasurableEquiv.prodAssoc w))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  intro x
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have h₁ := Finset.expect_le Finset.univ_nonempty fun U _ => Direct.signed (withRing s U) t x a b
  refine le_trans ?_ (add_le_add h₁ (gadget_here c s t x a b i j hk ha))
  simp only [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro U _
  apply Finset.expect_le_expect
  intro V _
  apply flag_union
  rintro ⟨hh,hs|hg⟩
  · exact Or.inl ⟨hh,hs⟩
  exact Or.inr ⟨hh,hg⟩


end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
