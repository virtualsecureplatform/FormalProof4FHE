module
public import FormalProof4FHE.TFHE.PBSTicketPi
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ticket
open Triple.Dormant
open scoped ENNReal
variable (q : Table) (n : ℕ)

/-- One finite seed for all the gates, including a single copy
of each evaluation table and each primitive error draw. -/
abbrev Stream := Secret × (MasksIn n × (Fin n → Sample q.high)) ×
  RingTape × SwitchMasks × ((i : RowSlot) → Sample (weights q i))

def render : Stream q n → Batch n :=
  Prod.map id (Prod.map
    (Prod.map id fun v i => draw 32 q.high (v i))
    (Prod.map id (Prod.map id fun v i =>
      draw (precision stock (some i)) (weights q i) (v i))))

theorem uniform_input :
    MeasurePreserving (fun (x : Fin n → Sample q.high) i => draw 32 q.high (x i))
      (uniform _) (Measure.pi (fun _ : Fin n => operand (rows q))) :=
  family (S := fun _ => Sample q.high) (T := fun _ => Word) (fun _ => draw 32 q.high)
    _ (fun _ => input_word q)

theorem uniform_rows :
    MeasurePreserving
      (fun (x : (i : RowSlot) → Sample (weights q i)) i =>
        draw (precision stock (some i)) (weights q i) (x i))
      (uniform _) (rowDist (rows q)) :=
  family (S := fun i => Sample (weights q i)) (T := fun i => TorusWord (precision stock (some i)))
    (fun _ => draw _ _) _ (key_word q)

theorem experiment :
    MeasurePreserving (render q n) (uniform (Stream q n)) (stockLaw (rows q) n) :=
  product (MeasurePreserving.id _) (product
    (product (MeasurePreserving.id _) (uniform_input q n))
    (product (MeasurePreserving.id _) (product (MeasurePreserving.id _) (uniform_rows q))))

theorem exact_risk (P : Batch n → Prop) :
    (uniform (Stream q n)).real {x | P (render q n x)} =
      (stockLaw (rows q) n).real (Set.ofPred P) :=
  ((experiment q n).hasLaw.measureReal_eq (p := P) ((Set.to_countable _).measurableSet))
end Circuit.Ticket
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
