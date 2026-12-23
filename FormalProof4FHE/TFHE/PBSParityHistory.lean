module
public import FormalProof4FHE.TFHE.PBSParitySelf
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

set_option exponentiation.threshold 8192

include t in
theorem start :
    (stockLaw rows (n+1)).real
      (Set.ofPred fun a => ¬active (Hybrid.query (Circuit.inputs bits a.1 a.2.1) o)) ≤ 1/2^5516 := by
  rw [Merge.experiment]
  have he := Hybrid.inactive t bits rows [] o 0 0 (by simp [Hybrid.computed])
  simp only [Hybrid.ask,Hybrid.picked,List.length_nil,Nat.not_lt_zero,ite_false,
    Nat.sub_zero] at he
  exact he

theorem beginning (hl : Fiber.linked (tail ++ [o])) (hn : tail.length ≤ 5516) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t (tail ++ [o]))) ≤
      1/2^5516 + charge tail.length := by
  have hu := average t rows o tail (Hybrid.input bits) hl hn
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (start t bits rows o) hu))
  refine measureReal_mono ?_
  intro a h
  exact or_iff_not_imp_left.mpr fun ha => ⟨not_not.mp ha,h⟩

theorem units (hl : Fiber.linked os) (hn : os.length ≤ 5517) (he : os ≠ []) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤
      1/2^5516 + charge (os.length-1) := by
  obtain ⟨tail,o,rfl⟩ : ∃ (tail : List Op) (o : Op), os = tail ++ [o] :=
    ⟨_,_,(List.dropLast_concat_getLast he).symm⟩
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hn ⊢
  exact beginning t bits rows o tail hl (by omega)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
