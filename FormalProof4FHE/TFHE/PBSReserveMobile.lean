module
public import FormalProof4FHE.TFHE.PBSPanelRepeat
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

/-- Earlier responses that can still be varied one at a time. -/
def mobile (j : ℕ) := ∃ d, Nibble.influence L n j d
def free := (Finset.range n).filter (mobile L n)
def lost := (free L n) \ (free L (n+1))
def counts (j : ℕ) := Pinned.ready (id : ℕ → ℕ) L j (L j)
def total := ((Finset.range n).filter (counts L)).card

theorem free_mem (j : ℕ) : j ∈ free L n ↔ j < n ∧ mobile L n j := by
  rw [free,Finset.mem_filter,Finset.mem_range]

theorem down {j : ℕ} (hj : j < n) (h : j ∈ free L (n+1)) : j ∈ free L n := by
  obtain ⟨d,hd⟩ := ((free_mem L (n+1) j).mp h).2
  exact (free_mem L n j).mpr ⟨hj,d,fun l hl => hd l (Nat.lt_succ_of_lt hl)⟩

theorem monotone : free L (n+1) ⊆ insert n (free L n) := by
  intro j hj
  have h := ((free_mem _ _ _).mp hj).1
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hh|rfl
  · exact Finset.mem_insert_of_mem (down L n hh hj)
  exact Finset.mem_insert_self _ _

theorem growing : (free L (n+1)).card ≤ (free L n).card+1 :=
  (Finset.card_le_card (monotone L n)).trans (Finset.card_insert_le _ _)

theorem shrinking (h : n ∉ free L (n+1)) :
    (free L (n+1)).card + (lost L n).card = (free L n).card := by
  have hs : free L (n+1) ⊆ free L n := by
    intro j hj
    exact (Finset.mem_insert.mp (monotone L n hj)).resolve_left (fun he => h (he ▸ hj))
  rw [lost,Finset.card_sdiff_of_subset hs,Nat.add_sub_of_le (Finset.card_le_card hs)]

theorem progress :
    total L (n+1) = total L n + if counts L n then 1 else 0 := by
  rw [total,total,Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  rw [add_zero]
end Circuit.Reserve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
