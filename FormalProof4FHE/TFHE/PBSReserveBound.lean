module
public import FormalProof4FHE.TFHE.PBSReserveCode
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

theorem encode : ∃ a, code L n a ∧ 16 * total L n + 4 * (free L n).card ≤ 5*a := by
  induction n with
  | zero =>
    refine ⟨0,⟨fun _ => 0,fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩,?_⟩
    simp [total,free]
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := ih
    have hp := progress L n
    by_cases hn : n ∈ free L (n+1)
    · obtain ⟨e,hs,he⟩ := new L n hn
      have hh : scaled 0 (coeff (L n) e) := ⟨1,isUnit_one,by rw [he];rfl⟩
      have hz := growing L n
      exact ⟨a+4,scaled_step L n ha 0 e hs hh,by split at hp <;> omega⟩
    have hh := shrinking L n hn
    by_cases he : counts L n
    · rw [ite_eq_left he] at hp
      by_cases hl : (lost L n).card < 4
      · obtain ⟨i,hi,e,hs,hm⟩ := available L n he hl
        exact ⟨_,scaled_step L n ha i e hs hm,by omega⟩
      exact ⟨a,keep L n ha,by omega⟩
    rw [ite_eq_right he] at hp
    exact ⟨a,keep L n ha,by omega⟩

theorem room {a : ℕ} (h : code L n a) : a ≤ 4 * capacity := by
  obtain ⟨f,hf⟩ := h
  have hi : Function.Injective f := fun i j he => hf i j fun _ _ => by rw [he]
  have hc := Fintype.card_le_of_injective f hi
  simp only [Direction,Suffix,Z,Fintype.card_fun,Fintype.card_fin,
    show 65536 = 16^4 by decide,←pow_mul] at hc
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 16)).mp hc
  unfold capacity
  exact hh.trans_eq (by ring)

/-- Every successful test consumes information or uses up earlier
isolated responses. No assumption about the source of the log. -/
theorem budget : 16 * total L n + 4 * (free L n).card ≤ 20 * capacity := by
  obtain ⟨a,ha,hh⟩ := encode L n
  have hm := room L n ha
  omega

theorem limit : total L n ≤ 6895 := by
  have h := budget L n
  rw [stock_capacity] at h
  omega
end Circuit.Reserve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
