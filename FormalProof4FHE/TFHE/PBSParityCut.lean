module
public import FormalProof4FHE.TFHE.PBSParitySegment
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

variable {p q : ℕ}

theorem shorter (H : Hybrid.Budget d p q) (xs ys : List Op)
    (h : Fiber.linked ys) (hn : ys.length ≤ 5516) :
    let G := (ys ++ xs).length
    let C := early t d bits rows xs ys
    let F := (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (ys ++ xs)))
    C - reserve ys.length ≤ F ∧ F ≤ C + reserve ys.length + G * (1/2^p) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (trim_bound t d bits rows xs ys h hn)
  obtain ⟨hf,hg⟩ := Hybrid.sandwich t d bits rows (ys ++ xs) H
  constructor <;> linarith only [hl,hu,hf,hg]

theorem circuit (H : Hybrid.Budget d p q) (hl : Fiber.linked os) (hn : os.length ≤ 5516) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      reserve os.length + Hybrid.estimate p q (Hybrid.pairs os) os.length :=
  (Hybrid.interval t d bits rows os H).2.trans
    (add_le_add (le_trans (le_abs_self _) (all t d bits rows os hl hn)) le_rfl)

theorem program (H : Hybrid.Budget d p q) (hl : Fiber.linked os) (hn : os.length ≤ 5516) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      reserve os.length + os.length * (1/2^p) :=
  (circuit t d bits rows os H hl hn).trans
    (add_le_add le_rfl (Hybrid.estimate_le H.finer _ _ (Hybrid.pairs_le _)))
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
