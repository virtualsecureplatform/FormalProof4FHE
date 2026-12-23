module
public import FormalProof4FHE.TFHE.PBSOverflowOrbit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open scoped Classical
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

def last : ℕ := Fintype.card Frame

theorem reached (k : Key) (x : Inputs 1) (j : ℕ) :
    state t b j k x ∈ reach (Merge.advanceState t k) j := by
  have he := future t b k x 0 j (by omega)
  rw [←he,Nat.sub_zero]
  exact entered _ _ _

theorem undo (j : ℕ) (h : last ≤ j) (k : Key) :
    ∃ g : Frame → Frame, g ∘ state t b (j+1) k = state t b j k := by
  obtain ⟨g,hg⟩ := recover (Merge.advanceState t k) j (Nat.le_succ_of_le h)
  refine ⟨g,?_⟩
  funext x
  rw [Function.comp_apply,Merge.transition]
  exact hg _ (reached t b k x j)

theorem upper (u : ℕ) (hl : last ≤ u) {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    value rows t b i a ≤ value rows t b u a := by
  rcases le_total i u with h|h
  · exact monotone rows t b ha h
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    choose g hg using undo t b i (hl.trans hi)
    have he := push μ ν (fun _ _ => True) (state t b (i+1)) g ha
    rw [show (fun k => g k ∘ state t b (i+1) k) = state t b i from funext hg] at he
    exact he.trans ih
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
