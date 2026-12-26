module
public import FormalProof4FHE.TFHE.PBSFourPeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Four
open Double
open Triple.Dormant

theorem swap_five {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, f a b c d e) =
      𝔼 c, 𝔼 d, 𝔼 e, 𝔼 b, 𝔼 a, f a b c d e := by
  rw [swap_four]
  apply Finset.expect_congr rfl
  intro c _
  apply Finset.expect_congr rfl
  intro d _
  have inner (b : B) : (𝔼 a, 𝔼 e, f a b c d e) = 𝔼 e, 𝔼 a, f a b c d e :=
    Finset.expect_comm _ _ _
  simp only [inner]
  rw [Finset.expect_comm]

variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)
theorem blocked4_average (k : Secret) (e : Fin 1 → Word) (r : RowWords) :
    (𝔼 a, 𝔼 U, 𝔼 W, flag (blocked4 t bits (k,(a,e),U,W,r))) ≤ 11/2^47 := by
  refine le_trans (Finset.expect_le_expect fun a _ =>
    Finset.expect_le_expect fun U _ => domination4 t bits k e r a U) ?_
  rw [swap_five]
  exact reference_bound k bits e t r

theorem blocked4_bound :
    (stockLaw rows 1).real (Set.ofPred (blocked4 t bits)) ≤ 11/2^47 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (reordered rows).measureReal_eq (p := fun z => blocked4 t bits (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨u,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (blocked4_average t bits q u x)
  apply Finset.expect_le_expect
  intro a _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl

def unavailable (v : Batch 1) := blocked t bits v ∨ stuck t bits v ∨ blocked4 t bits v

theorem unavailable_bound :
    (stockLaw rows 1).real (Set.ofPred (unavailable t bits)) ≤ 1922/2^54 := by
  exact (measureReal_union_le _ _).trans ((add_le_add (blocked_bound t bits rows)
    ((measureReal_union_le _ _).trans (add_le_add (stuck_bound t bits rows)
      (blocked4_bound t bits rows)))).trans (by norm_num))

theorem fourth_case (v : Batch 1) (h : remaining t bits (chain 4) v) :
    unavailable t bits v := by
  apply or_iff_not_imp_left.mpr
  intro hb
  apply or_iff_not_imp_left.mpr
  intro hs
  refine ⟨hb,hs,fun hw => ?_⟩
  have hp := h.2.2
  rw [show chain 4 = (0,0)::chain 3 by rfl,pending] at hp
  rcases hp with hp|⟨_,_,_,_,ht⟩
  · exact hs ((third_case t bits v ⟨h.1,h.2.1,hp⟩).resolve_left hb)
  have hz : Free (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2
      (tree (inputs bits v.1 v.2.1) (chain 2) 0)
      (tree (inputs bits v.1 v.2.1) (chain 2) 0) v.2.2.2.1) :=
    not_not.mp fun hn => hs ⟨hb,hn⟩
  exact ht (Or.inl ⟨hw,Or.inr ⟨hz,Or.inl rfl⟩⟩)

theorem remaining_four :
    (stockLaw rows 1).real (Set.ofPred (remaining t bits (chain 4))) ≤ 1922/2^54 := by
  exact (measureReal_mono (fun v h => fourth_case t bits v h)).trans (unavailable_bound t bits rows)

/-- Four repeated NANDs, same primitive draw and same key for every step. -/
theorem four :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain 4))) ≤ 3/2^41 := by
  have ha : (1:ℝ)/2^630 ≤ 1/2^80 := by gcongr <;> norm_num
  refine (circuit_bound rows t bits (chain 4)).trans ((add_le_add
    (add_le_add_left (add_le_add_left (add_le_add_right ha _) _) _)
    ((residual_bound t bits rows (chain 4)).trans
      (add_le_add_right (remaining_four t bits rows) _))).trans ?_)
  rw [chain,List.length_replicate]
  norm_num

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
