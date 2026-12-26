module
public import FormalProof4FHE.TFHE.PBSSlopeCheck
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
/-- Magnitude at ticket j in the consecutive blocks of sizes xs.
The default beyond the end is never used for a valid draw. -/
def lookup : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w::ws, j => if j < w then 0 else lookup ws (j-w) + 1

abbrev Sample (xs : List ℕ) := Bool × Fin xs.sum

def draw (b : ℕ) (xs : List ℕ) (x : Sample xs) : TorusWord b :=
  let z := (lookup xs x.2.val : ℤ)
  (BitVec.ofInt b (if x.1 then z else -z)).toFin

theorem lookup_sum {α : Type*} [AddCommMonoid α] (xs : List ℕ) (f : ℕ → α) :
    (∑ j : Fin xs.sum, f (lookup xs j.val)) =
      ∑ i : Fin xs.length, xs.get i • f i.val := by
  induction xs generalizing f with
  | nil =>
    change (∑ j : Fin 0, f (lookup [] j.val)) = ∑ i : Fin 0, ([] : List ℕ).get i • f i.val
    simp
  | cons w ws ih =>
    change _ = ∑ i : Fin (ws.length + 1), (w::ws).get i • f i.val
    rw [List.sum_cons,Fin.sum_univ_add,Fin.sum_univ_succ]
    have ha (j : Fin w) : lookup (w::ws) (Fin.castAdd ws.sum j).val = 0 := by
      simp [lookup,j.isLt]
    have hb (j : Fin ws.sum) :
        lookup (w::ws) (Fin.natAdd w j).val = lookup ws j.val + 1 := by
      simp [lookup]
    simp only [ha,hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fin.val_zero,
      Fin.val_succ,List.get_cons_zero]
    exact congrArg (w • f 0 + ·) (ih (fun j => f (j+1)))
end Circuit.Ticket
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
