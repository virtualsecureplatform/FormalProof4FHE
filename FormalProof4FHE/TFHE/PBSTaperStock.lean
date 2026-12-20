module
public import FormalProof4FHE.TFHE.PBSTaperFailure
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
open Cascade (route)
variable {n : ℕ} (a k : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => stockLaw rows (n+1)
local notation "I" => Signed.interrupted bits t

def extra (us ys : List Op) (b : Batch (n+1)) := ¬ I us b ∧ I (ys++us) b

theorem charged (us ys : List Op) (ha : 1 ≤ a) (hk : k < 2662)
    (hl : 2662+a+2 ≤ us.length) (hs : route a (ys++us)) :
    (μ).real (Set.ofPred (extra bits t us ys)) ≤ price a k us.length (ys++us).length := by
  apply Gates.average _ _ (price_nn _ _ hl)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq
    (p := fun z => extra bits t us ys (q,z)) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (price_nn _ _ hl)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (fixed a k (secret q) t (Circuit.inputs bits q (m,e)) x us ys ha hk hl hs)
  exact Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ =>
    monoFlag fun h => ⟨not_not.mp h.1,h.2⟩

theorem interruption {l : ℕ} (ha : 1 ≤ a) (hk : k < 2662) (hl : 2662+a+2 ≤ l)
    {B : ℝ} (os : List Op) (hs : route a os)
    (hb : ∀ y, y <:+ os → y.length ≤ l → (μ).real (Set.ofPred (I y)) ≤ B) :
    (μ).real (Set.ofPred (I os)) ≤ B + price a k l os.length := by
  by_cases h : os.length ≤ l
  · exact (hb _ (List.suffix_refl _) h).trans (le_add_of_nonneg_right (price_nn _ _ hl))
  have hx : ∃ ys us : List Op, ys++us = os ∧ us.length = l :=
    ⟨os.take (os.length-l),os.drop (os.length-l),List.take_append_drop _ _,by simp;omega⟩
  obtain ⟨ys,us,rfl,he⟩ := hx
  subst l
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (hb us ⟨ys,rfl⟩ le_rfl)
    (charged a k bits rows t us ys ha hk hl hs)))
  exact measureReal_mono fun b hh => or_iff_not_imp_left.mpr fun he => ⟨he,hh⟩
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
