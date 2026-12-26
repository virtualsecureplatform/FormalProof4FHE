module
public import FormalProof4FHE.TFHE.PBSAddressTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
open Transport (operandTree near)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)

def request (w : Batch (n+1)) :=
  query (withRing (secret w.1) w.2.2.1) t w.2.2.2.2
    (operandTree bits os w o.1) (operandTree bits os w o.2) w.2.2.2.1

abbrev Test := LowFields × RowWords

def observe (w : Batch (n+1)) (p : Test) :=
  signal (withRing (secret w.1) w.2.2.1) (request bits t os o w) w.2.2.2.1 p.2 p.1

def sample (w : Batch (n+1)) : Test := (fields (Transport.view bits t os o w), w.2.2.2.2)

def actual (w : Batch (n+1)) := observe bits t os o w (sample bits t os o w)

def outside (d : ℕ) (w : Batch (n+1)) :=
  Coupled.accurate d bits t w os o.1 ∧ Coupled.accurate d bits t w os o.2 ∧
    ¬ near bits t os o w

theorem detect (d : ℕ) (w : Batch (n+1)) (h : outside bits t os o d w) :
    alert d (actual bits t os o w) := by
  by_contra hn
  apply h.2.2
  have hx := h.1
  have hy := h.2.1
  simp only [Coupled.accurate,eval_tree] at hx hy
  have he := Native.gate_margin (d := d) .nand hx hy
  rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat] at he
  exact window _ _ _ _ _ he
    (exact_terms (withRing (secret w.1) w.2.2.1) (request bits t os o w) w.2.2.2.1 w.2.2.2.2) hn
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
