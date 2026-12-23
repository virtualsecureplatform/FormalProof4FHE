module
public import FormalProof4FHE.TFHE.PBSParityExtreme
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

def sample (G : Hybrid.Base n → Registers) (a : Batch (n+1)) :=
  disrupted (secret a.1) t a.2.2 (G ((a.1,a.2.2.1,a.2.2.2.2),a.2.1)) o tail

theorem average (G : Hybrid.Base n → Registers)
    (hl : Fiber.linked (tail ++ [o])) (hn : tail.length ≤ 5516) :
    (stockLaw rows (n+1)).real (Set.ofPred (sample t o tail G)) ≤ charge tail.length := by
  apply Gates.average _ _ (charge_nonneg _)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => sample t o tail G (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (charge_nonneg _)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact sequence (secret q) t x (fun R => G ((q,R,x),m,e)) o tail hl hn

theorem response (hl : Fiber.linked (tail ++ [o])) (hn : tail.length ≤ 5516) :
    Hybrid.response t d bits rows os o tail ≤ charge tail.length := by
  choose G hG using fun x : Hybrid.Base n =>
    maximize t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os o tail
  have hs := average t rows o tail G hl hn
  rw [Hybrid.probability] at hs
  exact (Hybrid.mean_le rows hG).trans hs
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
