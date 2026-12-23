module
public import FormalProof4FHE.TFHE.PBSReserveMobile
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Reserve
open Triple.Dormant Nibble
open scoped Classical
variable (L : HistoryLog) (n : ℕ)

theorem new (h : n ∈ free L (n+1)) :
    ∃ d, Nibble.silent L n d ∧ coeff (L n) d = 1 := by
  obtain ⟨d,hd⟩ := ((free_mem _ _ _).mp h).2
  refine ⟨d,fun j hj => ?_,(hd n (Nat.lt_succ_self _)).trans (ite_eq_left rfl)⟩
  rw [hd _ (Nat.lt_succ_of_lt hj),ite_eq_right (Ne.symm hj.ne)]

variable (J : Sites) (D : Directions)
def survives (i : Nibble.Stage) := ∀ j, J i = some j → j ∉ lost L n

theorem survives_some (h : Nibble.disjoint J) (hl : (lost L n).card < 4) :
    ∃ i : Nibble.Stage, i.val ≤ (lost L n).card ∧ survives L n J i := by
  by_contra! he
  let m := (lost L n).card
  let ix (i : Fin (m+1)) : Nibble.Stage := ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hl⟩
  have hx (i : Fin (m+1)) : ∃ j : ↥(lost L n), J (ix i) = some j.val := by
    have hi := he (ix i) (Nat.le_of_lt_succ i.isLt)
    unfold survives at hi
    push Not at hi
    obtain ⟨j,hj,hm⟩ := hi
    exact ⟨⟨j,hm⟩,hj⟩
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro i j hij
    have hh := h _ _ _ (hf i) ((hf j).trans (by rw [hij]))
    exact Fin.ext (congrArg (fun a : Nibble.Stage => a.val) hh)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  exact Nat.not_succ_le_self _ hc

theorem restore (hd : entries J D L n) (hn : ∀ i j, J i = some j → j < n)
    (i : Nibble.Stage) (h : survives L n J i) :
    ∃ d, Nibble.silent L n d ∧ coeff (L n) d = coeff (L n) (D i) := by
  cases hj : J i with
  | none =>
    exact ⟨_,fun j hl => by rw [hd i j hl,hj,ite_eq_right (by simp)],rfl⟩
  | some j =>
    have hl := hn i j hj
    have hm : j ∈ free L n := by
      refine (free_mem _ _ _).mpr ⟨hl,D i,fun l ht => ?_⟩
      simp only [hd i l ht,hj,Option.some.injEq]
    have hv : j ∈ free L (n+1) := by
      by_contra he
      exact h j hj (Finset.mem_sdiff.mpr ⟨hm,he⟩)
    obtain ⟨e,he⟩ := ((free_mem _ _ _).mp hv).2
    refine ⟨History.adjust (D i) e (-1),fun l ht => ?_,?_⟩
    · simp only [History.linear,hd i l ht,hj,Option.some.injEq,he l (Nat.lt_succ_of_lt ht)]
      rw [neg_one_mul,add_neg_cancel]
    rw [History.linear,he n (Nat.lt_succ_self _),ite_eq_right hl.ne,mul_zero,add_zero]

theorem available (h : counts L n) (hl : (lost L n).card < 4) :
    ∃ i : Nibble.Stage, i.val ≤ (lost L n).card ∧ ∃ d, Nibble.silent L n d ∧
      scaled i (coeff (L n) d) := by
  obtain ⟨j,d,_,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨i,hi,hs⟩ := survives_some L n j h₁ hl
  obtain ⟨e,he,hh⟩ := restore L n j d h₃ h₂ i hs
  exact ⟨i,hi,e,he,by rw [hh];exact h₄ i⟩
end Circuit.Reserve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
