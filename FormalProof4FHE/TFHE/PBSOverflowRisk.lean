module
public import FormalProof4FHE.TFHE.PBSOverflowFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable {d e : ℕ}

def entry : ℝ := 1/2^630 + 1/2^63

theorem joint (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    (g j : ℕ) (hgj : g ≤ j+1) {a : ℝ} (ha : 0 ≤ a) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      entry + (a * (g * (1/2^e)) + value rows t b j a) := by
  have hV := pooled rows t b h (Finset.range g) j
    (fun i hi => by have := Finset.mem_range.mp hi;omega) ha
  rw [Finset.card_range] at hV
  rw [Merge.experiment]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (inactive rows) (Merge.head rows t b hd hu))) hV))
  intro w hw
  refine or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨hk,h₀⟩ := not_or.mp he
  exact detect t b hd g w (not_not.mp hk) (not_not.mp h₀)
    ((Merge.missed t b hd w.1 w.2 _).mp hw)

theorem single (h : Mixed.witness d e) (i j : ℕ) (hij : i ≤ j) {a : ℝ} (ha : 0 ≤ a) :
    ((μ).prod ν).real {w |
      Aggregate.close (secret w.1.1) 42 (Merge.result t w.1 (state t b i w.1 w.2))
        (Merge.intended b i) ∧ ¬Merge.good t b d w.1 w.2 (i+1)} ≤
      1/2^630 + (a*(1/2^e) + value rows t b j a) := by
  have hV := pooled rows t b h {i} j (by simpa using hij) ha
  rw [Finset.card_singleton,Nat.cast_one,one_mul] at hV
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (inactive rows) hV))
  rintro w ⟨hx,hf⟩
  rw [Merge.good,Merge.transition,Merge.intended_next] at hf
  exact or_iff_not_imp_left.mpr fun hk => ⟨i,Finset.mem_singleton_self _,not_not.mp hk,hx,hx,hf⟩
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
