module
public import FormalProof4FHE.TFHE.PBSBackwardAccurate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- Under an accurate starting output, reachability is exact, including
the polarity of every successive NAND. -/
theorem exact_path (hd : 42 ≤ d) (k : Key) (x : Inputs 1)
    (ha : ActiveKey (secret k.1)) (i g : ℕ) (hi : good t b d k x i) :
    danger t d g k (state t b i k x) ↔ ∃ j, i < j ∧ j ≤ i+g ∧ ¬good t b d k x j := by
  induction g generalizing i with
  | zero =>
    change False ↔ _
    exact iff_of_false id (by rintro ⟨j,hj,hj',_⟩;omega)
  | succ g ih =>
    change bad t d k (state t b i k x) ∨
      allowed t d k (state t b i k x) ∧
        danger t d g k (advanceState t k (state t b i k x)) ↔ _
    rw [bad_iff t b hd ha hi,←Merge.transition]
    by_cases hn : good t b d k x (i+1)
    · rw [ih (i+1) hn]
      have hall : allowed t d k (state t b i k x) := ⟨ha,intended b i,hi⟩
      simp only [hn,not_true_eq_false,false_or,hall,true_and]
      refine ⟨fun ⟨j,hj,hj',hf⟩ => ⟨j,by omega,by omega,hf⟩,?_⟩
      rintro ⟨j,hj,hj',hf⟩
      have hne : j ≠ i+1 := fun he => hf (he.symm ▸ hn)
      exact ⟨j,by omega,by omega,hf⟩
    exact iff_of_true (Or.inl hn) ⟨i+1,by omega,by omega,hn⟩

theorem exact_chain (hd : 42 ≤ d) (k : Key) (x : Inputs 1)
    (ha : ActiveKey (secret k.1)) (g : ℕ) (hi : good t b d k x 0) :
    Tilt.failure b t d (chain (g+1)) (Merge.plug (k,x)) ↔
      danger t d g k (state t b 0 k x) := by
  rw [Merge.missed t b hd,exact_path t b hd k x ha _ g hi]
  constructor
  · rintro ⟨j,hj,hf⟩
    have hne : j ≠ 0 := fun he => hf (he.symm ▸ hi)
    exact ⟨j,by omega,by omega,hf⟩
  exact fun ⟨j,_,hj,hf⟩ => ⟨j,by omega,hf⟩
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
