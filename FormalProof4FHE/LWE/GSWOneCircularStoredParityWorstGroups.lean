import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDisclosure

/-! # Disclosing different groups of mask rows in every column -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)


variable (k : ℕ) {T : Type} (read : Batch k → T)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)


variable {r : ℕ} (group : T → Fin (count k) → Fin (dimension k) → Fin r)

/-- Each leaf can use every body and every group sum in each mask column.
Any sequence of observations that gives the same leaf on equal sums fits. -/
def grouped : Prop :=
  ∀ t (A B : Table k) y, (∀ j c, (∑ i, if group t j i = c then A i j else (0:R)) =
    ∑ i, if group t j i = c then B i j else (0:R)) →
    (read (A,y) = t ↔ read (B,y) = t)

theorem grouped_free (hg : grouped k read group) (s : Secret k) (t : T)
    (h : ∀ j, ∃ a b, group t j a = group t j b ∧ s a = true ∧ s b = false) :
    free k read s t := by
  choose a b hab ha hb using h
  intro z
  let Z : Table k := Matrix.of fun i j ↦
    (if i = a j then z j else 0) - (if i = b j then z j else 0)
  refine ⟨Z,?_,fun A y ↦ hg t _ _ y ?_⟩
  · funext j
    simp only [vecMul,dotProduct,Z,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib,
      mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [binaryEmbed,ha,hb]
  intro j c
  have hp (i : Fin N) (x : R) : (if group t j i = c then x else 0) =
      (if group t j i = c then (1:R) else 0) * x := by split <;> simp
  conv_lhs => arg 2; ext i; rw [hp]
  conv_rhs => arg 2; ext i; rw [hp]
  simp only [Matrix.add_apply,Z,Matrix.of_apply,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hab,sub_self,add_zero]

theorem grouped_card (hg : grouped k read group) (t : T) :
    (exceptions k read t).card ≤ M * 2^r := by
  let g : Fin M × (Fin r → Bool) → Secret k := fun p i ↦ p.2 (group t p.1 i)
  refine (Finset.card_le_card (t := Finset.univ.image g) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  have h : ¬∀ j, ∃ a b, group t j a = group t j b ∧ s a = true ∧ s b = false :=
    fun hc ↦ hn (grouped_free k read group hg s t hc)
  push Not at h
  obtain ⟨j,hj⟩ := h
  let d : Fin r → Bool := fun c ↦ decide (∃ i, group t j i = c ∧ s i = true)
  refine Finset.mem_image.mpr ⟨(j,d),Finset.mem_univ _,?_⟩
  funext i
  change d (group t j i) = s i
  cases hi : s i
  · simp only [d,decide_eq_false_iff_not]
    rintro ⟨a,ha,hb⟩
    have hh := hj a i ha hb
    simp [hi] at hh
  simp only [d,decide_eq_true_eq]
  exact ⟨i,rfl,hi⟩

theorem grouped_bound [Fintype T] (hg : grouped k read group)
    (L : T → Finset (Secret k)) (b : ℕ) (hb : ∀ t, (L t).card ≤ b) :
    hitRate k read L ≤ (((M * 2^r : ℕ) : ℝ) + b) / 2^N :=
  hit_bound k read L _ b (grouped_card k read group hg) hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
