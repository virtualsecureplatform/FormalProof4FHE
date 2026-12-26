module
public import FormalProof4FHE.TFHE.PBSNibbleReplay
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable (C : Cells) (J : Sites) (D : Directions) (L : HistoryLog) (u : Draw)

theorem selected {n : ℕ} (hd : disjoint J) (he : entries J D L n)
    (i : Stage) (j : ℕ) (hs : J i = some j) (hj : j < n) :
    seen k (L j) (W + batch D (displacement k J L W u)) =
      seen k (L j) W + offset (bits (seen k (L j) W)) (u i) := by
  rw [one k _ W D _ i]
  · simp only [displacement,old,hs]
  · rw [he i j hj,ite_eq_left hs]
  intro l hl
  rw [he l j hj,ite_eq_right (fun h => hl (hd l i j h hs))]

theorem compensate {n : ℕ} (hd : disjoint J) (he : entries J D L n)
    (hb : ∀ i j, J i = some j → j < n)
    {V : SwitchMasks} (h : W + batch D (displacement k J L W u) =
      V + batch D (displacement k J L V u)) :
    displacement k J L W u = displacement k J L V u := by
  funext i
  cases hs : J i with
  | none => simp only [displacement,old,hs]
  | some j =>
    have hh := congrArg (fun T => bits (seen k (L j) T)) h
    rw [selected k W J D L u hd he i j hs (hb _ _ hs),
      selected k V J D L u hd he i j hs (hb _ _ hs),moves,moves] at hh
    simp only [displacement,old,hs,add_right_cancel hh]

theorem pinned {n : ℕ} (hc : respects C J) (hd : disjoint J) (he : entries J D L n)
    (j : ℕ) (hj : j < n) :
    fix (C j) (Merge.frame t (attach k (W + batch D (displacement k J L W u))) (L j)) =
      fix (C j) (Merge.frame t (attach k W) (L j)) := by
  by_cases h : ∃ i, J i = some j
  · obtain ⟨i,hs⟩ := h
    have ha := hc i _ hs
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ha
    rw [hb]
    exact congrArg (Prod.mk b) ((congrArg Transport.angles
      (selected k W J D L u hd he i j hs hj)).trans (stays _ _))
  rw [unchanged t k (L j) W D _ (fun i => by rw [he _ _ hj,ite_eq_right (not_exists.mp h i)])]
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
