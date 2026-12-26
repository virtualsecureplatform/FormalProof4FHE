module
public import FormalProof4FHE.TFHE.PBSOrderMixOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (WordPair Alphabet letter)
open ShuffleSum (preimage disp fibres)
variable (L U V : List Z) (I : Finset ℕ) (j : ℕ)
set_option exponentiation.threshold 20000

def built (L : List Z) (I : Finset ℕ) :=
  L.length = 5 * I.card ∧ (∀ a ∈ L, ∃ i ∈ I, layer i a) ∧
    ∀ z, paths L z ≤ 272^I.card

theorem extend (hs : ∀ i ∈ I, i < j) (h : built L I) (hu : U.length = 5)
    (he : ∀ a ∈ U, layer j a) : built (U ++ L) (insert j I) := by
  have hn : j ∉ I := fun hh => (lt_irrefl j) (hs _ hh)
  rw [built,Finset.card_insert_of_notMem hn,List.length_append,hu,h.1]
  refine ⟨by omega,?_,fun z => ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with hh|hh
    · exact ⟨j,Finset.mem_insert_self _ _,he _ hh⟩
    obtain ⟨i,hi,hb⟩ := h.2.1 a hh
    exact ⟨i,Finset.mem_insert_of_mem hi,hb⟩
  rw [pow_succ']
  refine step L U z (2^j) ?_ h.2.2 he hu
  intro a ha
  obtain ⟨i,hi,hb⟩ := h.2.1 a ha
  exact smaller _ _ hb (hs i hi)

theorem select (h : full L I) :
    ∃ U V, built U I ∧ built V I ∧ (U++V).Subperm L := by
  induction I using Finset.induction_on_max with
  | empty =>
    refine ⟨[],[],?_,?_,by simp [List.subperm_iff_count]⟩ <;>
      simp only [built,List.length_nil,Finset.card_empty,mul_zero,List.not_mem_nil,
        false_implies,implies_true,paths,pow_zero,true_and] <;> intro z <;> split <;> decide
  | insert j I hs ih =>
    obtain ⟨U,V,hu,hv,ht⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    let A := (slice L j).take 10
    have ha : A.length = 10 := by
      rw [List.length_take,min_eq_left (h j (Finset.mem_insert_self _ _))]
    have he (b) (hb : b ∈ A) : layer j b :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hb)).2
    refine ⟨A.take 5 ++ U,A.drop 5 ++ V,
      extend _ _ _ _ hs hu (by rw [List.length_take,ha];rfl)
        (fun b hb => he b (List.mem_of_mem_take hb)),
      extend _ _ _ _ hs hv (by rw [List.length_drop,ha])
        (fun b hb => he b (List.mem_of_mem_drop hb)),?_⟩
    refine (cross _ _ _ _).subperm.trans ?_
    rw [List.take_append_drop]
    refine separate L A (U ++ V) (fun a => decide (layer j a))
      (List.take_sublist 10 (slice L j)).subperm ht ?_
    intro a hb
    have hm : ∃ i ∈ I, layer i a :=
      (List.mem_append.mp hb).elim (hu.2.1 a) (hv.2.1 a)
    obtain ⟨i,hi,hx⟩ := hm
    exact decide_eq_false (distinct _ _ hx (hs i hi))
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
