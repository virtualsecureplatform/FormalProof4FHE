import FormalProof4FHE.LWE.GSWOneCircularMajorityBasisSpan

/-! # Agreement-set interpolation for the XOR of majorities -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityAgreement
open Finset

open MajorityBasis (maj term Degree bits low weight Reach term_tag twice mem_low)

/-! ## Removing one majority factor on the agreement set -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

def allowed (d : ℕ) (A : Point) (S : Tag) :=
  ∀ h : (low d A).Nonempty, (low d A).min' h ∉ S

def parity (X : Point) : K := ∑ i, maj (X i)

theorem selected {A : Point} {S : Tag} {d : ℕ}
    (h : ¬ allowed d A S) :
    ∃ i ∈ S, i ∈ low d A ∧ ∀ (B : Point) T, low d B = low d A → i ∉ T → allowed d B T := by
  unfold allowed at h
  push Not at h
  obtain ⟨h,hs⟩ := h
  exact ⟨_,hs,min'_mem _ h,fun B T he hh ↦ by unfold allowed; rw [he]; exact fun _ ↦ hh⟩

theorem isolate (X : Point) (i : I) :
    maj (X i) = parity X + ∑ j ∈ (univ : Tag).erase i, maj (X j) := by
  rw [parity,← sum_erase_add _ _ (mem_univ i),add_comm _ (maj _),add_assoc,twice,add_zero]

theorem relation {A X : Point} {S : Tag} {i : I} (hi : i ∈ S) :
    term A S X =
      term A (S.erase i) X * parity X +
        ∑ j ∈ (univ : Tag).erase i, term A (insert j (S.erase i)) X := by
  simp only [← term_tag,← mul_sum,← mul_add,← isolate]
  rw [term_tag,insert_erase hi]

theorem smaller {A B : Point} {d : ℕ} {S T : Tag} {i : I}
    (hi : i ∈ low d A) (he : ∀ (C : Point) U, low d C = low d A → i ∉ U → allowed d C U)
    (hs : i ∉ S) (h : Reach d d A S B T) :
    allowed d B T ∨ MajorityBasis.weight d B < MajorityBasis.weight d A := by
  by_cases hh : low d B = low d A
  · have hh₀ := (mem_low d A i).mp hi
    exact Or.inl (he B T hh (h.safe i hs (by omega)))
  have := h.change hh
  right
  omega

end

/-! ## Agreement-set interpolation by descent in the integer weight -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

variable {E : Type} {d : ℕ}

theorem remove (M : Submodule K (E → K)) (X : E → Point)
    {f : (Point) → K} (hf : Degree (bits m t) d f) (hx : ∀ x, parity (X x) = f (X x))
    {A : Point} (ha : MajorityBasis.Small A) (S : Tag)
    (h : ∀ B T, MajorityBasis.Small B →
      (allowed d B T ∨ MajorityBasis.weight d B < MajorityBasis.weight d A) →
      (fun x ↦ term B T (X x)) ∈ M) : (fun x ↦ term A S (X x)) ∈ M := by
  by_cases hs : allowed d A S
  · exact h _ _ ha (.inl hs)
  obtain ⟨i,hi,h₁,h₂⟩ := selected hs
  have hp : (fun x ↦ term A (S.erase i) (X x) * f (X x)) ∈ M := by
    have he := MajorityBasis.polynomial_into M X d hf ha (S.erase i) (fun _ ↦ 1)
      (fun B T hb hr ↦ by
        simpa only [one_mul] using! h B T hb (smaller h₁ h₂ (notMem_erase _ _) hr))
    simpa only [one_mul] using! he
  have ht (j : I) (hj : j ∈ (univ : Tag).erase i) :
      (fun x ↦ term A (insert j (S.erase i)) (X x)) ∈ M :=
    h _ _ ha (Or.inl (h₂ _ _ rfl (by simp [(mem_erase.mp hj).1.symm])))
  have he : (fun x ↦ term A S (X x)) =
      (fun x ↦ term A (S.erase i) (X x) * f (X x)) +
        ∑ j ∈ (univ : Tag).erase i, fun x ↦ term A (insert j (S.erase i)) (X x) := by
    funext x
    simp only [Pi.add_apply,Finset.sum_apply,← hx]
    exact relation hi
  rw [he]
  exact M.add_mem hp (M.sum_mem ht)

theorem restrict [Fintype E] (M : Submodule K (E → K)) (X : E → Point)
    (hi : Function.Injective X) {f : (Point) → K} (hf : Degree (bits m t) d f)
    (hx : ∀ x, parity (X x) = f (X x))
    (h : ∀ A S, MajorityBasis.Small A → allowed d A S → (fun x ↦ term A S (X x)) ∈ M) : M = ⊤ := by
  apply MajorityBasis.spans M X hi
  suffices hs : ∀ r, ∀ A S, MajorityBasis.weight d A = r → MajorityBasis.Small A →
      (fun x ↦ term A S (X x)) ∈ M from fun A S ha ↦ hs _ _ _ rfl ha
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A S he ha
    apply remove M X hf hx ha
    intro B T hb hh
    rcases hh with hh | hh
    · exact h B T hb hh
    exact ih _ (hh.trans_eq he) B T rfl hb

end

/-! ## Bounding the number of agreements by the allowed indices -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))

abbrev Short (m : ℕ) := {a : Finset (Fin (2*m+1)) // a.card ≤ m}

def forget (A : I → Short m) (i : I) := (A i).val

abbrev Indices (d m t : ℕ) :=
  Σ A : Fin t → Short m, {S : Finset (Fin t) // allowed d (forget A) S}

theorem dimension {E : Type} [Fintype E] (X : E → Point) (hi : Function.Injective X)
    {d : ℕ} {f : (Point) → K} (hf : Degree (bits m t) d f)
    (hx : ∀ x, parity (X x) = f (X x)) :
    Fintype.card E ≤ Fintype.card (Indices d m t) := by
  let T : Indices d m t → E → K := fun i x ↦ term (forget i.1) i.2.val (X x)
  have hh : Submodule.span K (Set.range T) = ⊤ := by
    apply restrict _ X hi hf hx
    intro A S ha hs
    apply Submodule.subset_span
    exact ⟨⟨fun i ↦ ⟨A i,ha i⟩,S,hs⟩,rfl⟩
  have ht := finrank_span_le_card (R := K) (Set.range T)
  rw [hh,finrank_top,Module.finrank_pi,Set.toFinset_card] at ht
  exact ht.trans (Fintype.card_range_le T)

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityAgreement
