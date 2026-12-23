module
public import FormalProof4FHE.TFHE.PBSReserveTrace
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
variable (t : Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
    (V : SwitchMasks) (C : Cells) (os : List Op)

theorem omitted {A : Pinned.Test} (h : hits t k f V C A os < os.length) :
    ∃ l a u, os = u ++ a::l ∧ ¬A l a (replay t k f C l V) := by
  induction os with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    by_cases ha : A l a (replay t k f C l V)
    · rw [hits,ite_eq_left ha,List.length_cons] at h
      obtain ⟨r,b,u,he,hn⟩ := ih (Nat.lt_of_succ_lt_succ h)
      exact ⟨r,b,a::u,by rw [List.cons_append,←he],hn⟩
    exact ⟨l,a,[],rfl,ha⟩

theorem obstruction (hl : 6895 < os.length) :
    ∃ l a u, os = u ++ a::l ∧
      ∀ m, ¬Pinned.within l a m (replay t k f C l V) := by
  have hh : hits t k f V C unrestricted os < os.length :=
    lt_of_le_of_lt (below t k f V C os (A := unrestricted) (fun _ _ _ x => x)) hl
  obtain ⟨l,a,u,h₁,h₂⟩ := omitted t k f V C os hh
  refine ⟨l,a,u,h₁,?_⟩
  rintro m ⟨p,hp⟩
  exact h₂ (all_locations l _ a _ hp)

def gap {n : ℕ} (bits : Fin (n+1) → Bool) (a : Batch (n+1)) :=
  ∃ l o u, os = u ++ o::l ∧ ∀ m, ¬Pinned.within l o m (Panel.survey t bits l a)

/-- Failure of the counting criterion, irrespective of decryption. -/
theorem certain (rows : RowLaws stock) {n : ℕ} (bits : Fin (n+1) → Bool)
    (hl : 6895 < os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (gap t os bits)) = 1 := by
  have he : Set.ofPred (gap t os bits) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    exact obstruction t (a.1,a.2.2.1,a.2.2.2.2) (Circuit.inputs bits a.1 a.2.1)
      a.2.2.2.1 (fun _ => none) os hl
  rw [he,probReal_univ]

theorem self_chain (rows : RowLaws stock) (bits : Fin 1 → Bool) (g : ℕ)
    (h : 6895 < g) :
    (stockLaw rows 1).real (Set.ofPred (gap t (chain g) bits)) = 1 :=
  certain t _ rows bits (by simpa only [chain,List.length_replicate] using h)
end Circuit.Reserve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
