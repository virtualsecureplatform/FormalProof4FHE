module
public import FormalProof4FHE.TFHE.PBSLoggedPlan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op)
local notation "S" => setup k
local notation "E" => errors k

def unfoldWith (bs : List Op) (r : Fin bs.length → Cipher → Vector) : Cells bs :=
  play fun y i => ColumnLaw.observe S E (plan t k f bs y i) (r i (plan t k f bs y i))

theorem characterize (bs : List Op) (r : Fin bs.length → Cipher → Vector) (y : Cells bs) :
    unfoldWith t k f bs r = y ↔
      ∀ i, ColumnLaw.observe S E (plan t k f bs y i) (r i (plan t k f bs y i)) = y i :=
  unique _ (respond _ (prior t k f bs) (fun i c => ColumnLaw.observe S E c (r i c))) y

theorem sequence (bs : List Op) (r : Fin (o::bs).length → Cipher → Vector) :
    unfoldWith t k f (o::bs) r =
    let y := ColumnLaw.observe S E (Hybrid.query f o) (r 0 (Hybrid.query f o))
    Fin.cons y (unfoldWith t k (advance t k f y) bs (Fin.tail r)) := by
  let y := ColumnLaw.observe S E (Hybrid.query f o) (r 0 (Hybrid.query f o))
  let z := unfoldWith t k (advance t k f y) bs (Fin.tail r)
  change _ = (Fin.cons y z : Fin (bs.length+1) → ColumnLaw.Cell)
  rw [characterize]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [plan,Fin.cons_zero,y]
  have ht : Fin.tail ((Fin.cons y z : Fin (bs.length+1) → ColumnLaw.Cell)) = z := by funext i;simp
  simp only [plan,Fin.cons_zero,Fin.cons_succ,ht]
  exact (characterize t k (advance t k f y) bs (Fin.tail r) z).mp rfl j

theorem split (bs : List Op) (r : Fin (o::bs).length → Cipher → Vector) :
    safe t d k v f (o::bs) (unfoldWith t k f (o::bs) r) ↔
    let y := ColumnLaw.observe S E (Hybrid.query f o) (r 0 (Hybrid.query f o))
    acceptsFrame t d k v f o y ∧ safe t d k (Hybrid.update v o)
      (advance t k f y) bs (unfoldWith t k (advance t k f y) bs (Fin.tail r)) := by
  rw [sequence,safe]
  simp
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
