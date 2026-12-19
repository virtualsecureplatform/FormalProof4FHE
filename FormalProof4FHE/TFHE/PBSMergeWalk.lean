module
public import FormalProof4FHE.TFHE.PBSMergeReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)

def intended (j : ℕ) := logic (Shared.Circuit.source b) (chain (j+1)) 0

theorem intended_next (j : ℕ) :
    intended b (j+1) = Gate.nand.truth (intended b j) (intended b j) := by
  unfold intended
  rw [chain_step (j+1)]
  rfl

def tagAt (k : Key) (m : Inputs 1) (i : ℕ) := (intended b i,state t b i k m)

def good (k : Key) (m : Inputs 1) (i : ℕ) :=
  Aggregate.close (secret k.1) d (result t k (state t b i k m)) (intended b i)

theorem missed {d : ℕ} (hd : 42 ≤ d) (k : Key) (m : Inputs 1) (g : ℕ) :
    Tilt.failure b t d (chain g) (plug (k,m)) ↔ ∃ i < g, ¬ good t b d k m i := by
  induction g with
  | zero => simp [Tilt.failure,chain]
  | succ g ih =>
    have he : Tilt.wordOK d (secret k.1)
        (wires (secret k.1) t (Circuit.inputs b k.1 m) (chain (g+1)) k.2 0)
        (intended b g) ↔ good t b d k m g := by
      rw [wire,Profile.word hd];rfl
    constructor
    · rintro ⟨i,hi,h⟩
      cases i with
      | zero => exact ⟨g,by omega,fun q => h (he.mpr q)⟩
      | succ i =>
        rw [chain_step,List.length_cons] at hi
        rw [chain_step] at h
        obtain ⟨l,hl,hu⟩ := ih.mp ⟨i,Nat.lt_of_succ_lt_succ hi,h⟩
        exact ⟨l,by omega,hu⟩
    rintro ⟨i,hi,h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|hl
    · obtain ⟨l,hl,hu⟩ := ih.mpr ⟨i,hl,h⟩
      rw [chain_step]
      exact ⟨l+1,by simp only [List.length_cons];omega,hu⟩
    subst i
    exact ⟨0,by simp [chain],fun q => h (he.mp q)⟩

theorem tags (k : Key) (m : Inputs 1) {i j : ℕ}
    (h : tagAt t b k m i = tagAt t b k m j) (n : ℕ) :
    tagAt t b k m (i+n) = tagAt t b k m (j+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [tagAt,Prod.mk.injEq] at ih
    simp only [Nat.add_succ,tagAt,intended_next,transition,ih.1,ih.2]
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
