module
public import FormalProof4FHE.TFHE.PBSPaddedFill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {m : ℕ} {ρ : Type} [Fintype ρ] [Nonempty ρ]
variable {α : Fin m → Type} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
variable (v : Exposure.Trace ρ) (F : (j : Fin m) → Exposure.Cell → RingTape → α j → Space)
variable (j : Fin m) (R : RingTape)


variable (P : Extra α × ρ → Space → Prop)

def stable :=
  ∀ w w' y, (∀ a < j.val, (fill v F).get R w a = (fill v F).get R w' a) →
    P w y → P w' y

/- Evaluate the original comparison on the equivalence closure of
the test on admitted prefixes. This avoids inferring the guard from
the observed vertex values. -/
omit [Nonempty ρ] [∀ j, Nonempty (α j)] in
theorem accepted (h : Exposure.Supplies v j (F j)) (hp : stable v F j R P) :
    (𝔼 w, flag (v.ok R w.2 j ∧ P w ((fill v F).get R w j))) ≤
    ∑ i, 𝔼 w, 𝔼 u, flag (v.ok R w.2 j ∧ P w (F j i R u)) := by
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  rw [←Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  let Q := fun z y => ∃ z', v.ok R z' j ∧ (∀ a < j.val, v.get R z a = v.get R z' a) ∧ P (x,z') y
  have hv : ∀ z z' y, (∀ a < j.val, v.get R z a = v.get R z' a) → Q z y → Q z' y := by
    rintro z z' y hg ⟨z₀,h₀,he,hp⟩
    exact ⟨z₀,h₀,fun a ha => (hg _ ha).symm.trans (he _ ha),hp⟩
  refine le_trans ?_ ((h.2 R Q hv).trans ?_)
  · refine Finset.expect_le_expect fun z _ => monoFlag ?_
    rintro ⟨ha,hb⟩
    rw [real v F j R x z ha] at hb
    exact ⟨ha,z,ha,fun _ _ => rfl,hb⟩
  refine Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun z _ =>
    Finset.expect_le_expect fun u _ => monoFlag ?_
  rintro ⟨ha,z',hb,he,hp'⟩
  exact ⟨ha,hp _ _ _ (past v F j R x z' z hb ha (fun a h => (he a h).symm)) hp'⟩

omit [Nonempty ρ] in
theorem rejected (hp : stable v F j R P) :
    (𝔼 w, flag (¬v.ok R w.2 j ∧ P w ((fill v F).get R w j))) =
    𝔼 w, 𝔼 u, flag (¬v.ok R w.2 j ∧ P w (F j 0 R u)) := by
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  rw [Finset.expect_comm,Finset.expect_comm (f := fun x z =>
    𝔼 u, flag (¬v.ok R z j ∧ P (x,z) (F j 0 R u)))]
  apply Finset.expect_congr rfl
  intro z _
  by_cases hz : v.ok R z j
  · simp [hz]
  simp only [hz,not_false_eq_true,true_and,backup v F j R _ z hz]
  refine vary j (fun x u => flag (P (x,z) (F j 0 R u))) ?_
  intro x u w
  exact congrArg flag (propext ⟨hp _ _ _ (earlier v F j R x z w),
    hp _ _ _ (fun a ha => (earlier v F j R x z w a ha).symm)⟩)

theorem decide_once (A B : Prop) :
    flag B = flag (A ∧ B) + flag (¬A ∧ B) := by
  by_cases h : A <;> simp [h]

set_option maxHeartbeats 550000 in
omit [Nonempty ρ] in
theorem all (h : Exposure.Supplies v j (F j)) :
    Exposure.Supplies (fill v F) j (F j) := by
  refine ⟨h.1,?_⟩
  intro S Q hq
  have he := rejected v F j S Q hq
  let B i := 𝔼 w, 𝔼 u, flag (¬v.ok S w.2 j ∧ Q w (F j i S u))
  have hh : B 0 ≤ ∑ i, B i :=
    Finset.single_le_sum (f := B) (fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => flag_nonneg _) (Finset.mem_univ _)
  have ht := add_le_add (accepted v F j S Q h hq) (he.le.trans hh)
  unfold B at ht
  simp only [←Finset.sum_add_distrib,←Finset.expect_add_distrib,←decide_once] at ht
  simpa only [show ∀ w, (fill v F).ok S w j = True from fun _ => rfl,true_and] using ht
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
