module
public import FormalProof4FHE.TFHE.PBSGroupedPeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {ρ α : Type} [Fintype ρ] [Fintype α] [Nonempty α]
   (v : Exposure.Trace ρ) (F : RingTape → α → Space)
/-- Put a reference value in front of the trace. The component in
the product expectation is a comparison variable only. -/
def front : Exposure.Trace (α × ρ) where
  get R w
    | 0 => F R w.1
    | j+1 => v.get R w.2 j
  ok R w
    | 0 => True
    | j+1 => v.ok R w.2 j
  earlier := by
    rintro R w (_|a) (_|b) h
    · omega
    · omega
    · exact fun _ => trivial
    exact v.earlier R w.2 a b (Nat.lt_of_succ_lt_succ h)

theorem head (hf : Light F) : Available (front v F) 0 := by
  refine ⟨α,inferInstance,inferInstance,fun _ => F,fun _ => hf,?_⟩
  intro R P hp
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun (_ : Exposure.Cell) => 𝔼 w, 𝔼 u, flag ((front v F).ok R w 0 ∧ P w (F R u)))
    (fun _ _ => Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
    (Finset.mem_univ (0 : Exposure.Cell)))
  simp only [front,true_and,← Finset.univ_product_univ,Finset.expect_product]
  have hr (u : α) : (𝔼 z, 𝔼 w, flag (P (u,z) (F R w))) =
      𝔼 w, 𝔼 z, flag (P (u,z) (F R w)) := Finset.expect_comm _ _ _
  simp_rw [hr]
  rw [Finset.expect_comm (f := fun u w => 𝔼 z, flag (P (u,z) (F R w)))]
  refine Finset.expect_le_expect fun u _ => ?_
  rw [Finset.expect_comm (f := fun w z => flag (P (w,z) (F R u)))]
  refine Finset.expect_le_expect fun z _ => ?_
  simpa only [Fintype.expect_const] using (Finset.expect_le_expect (s := Finset.univ)
    (fun w _ => monoFlag (hp (u,z) (w,z) (F R u) (fun j h => by omega))))

omit [Nonempty α] in
theorem shift (j : ℕ) (h : Available v j) : Available (front v F) (j+1) := by
  obtain ⟨β,_,_,G,hg⟩ := h
  refine ⟨β,inferInstance,inferInstance,G,hg.1,?_⟩
  intro R P hp
  simp only [front,← Finset.univ_product_univ,Finset.expect_product]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun u _ => hg.2 R (fun z => P (u,z)) ?_
  intro z z' x he
  apply hp
  rintro (_|i) hi
  · rfl
  exact he i (Nat.lt_of_succ_lt_succ hi)
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
