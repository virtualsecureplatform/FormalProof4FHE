module
public import FormalProof4FHE.TFHE.PBSLettersStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

variable (k : Response.Fixed) (t : Twiddles)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

open Harmonic (Tuple requests)
open Sparse (issued)
variable (f : Hybrid.Registers)
variable {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

local notation "op" => ((0,0) : Op)
local notation "X" => Hybrid.query f op
variable (bs : List Op)

theorem law (hb : ∀ o ∈ bs, o = op) (q : Tuple (op::bs).length) (a z : Row) :
    (𝔼 u, flag (a + total (issued t k f (op::bs) u) q = z)) =
      PhaseSum.weight (sample k t) (state k) (weights q)
        (state k X) (a + row (q 0) (Hybrid.query f op)) z := by
  induction bs generalizing f a with
  | nil =>
    have he (u) : total (issued t k f [op] u) q = row (q 0) (Hybrid.query f op) := by
      refine (Fin.sum_univ_succ (fun j : Fin (0+1) => row (q j) (issued t k f [op] u j))).trans ?_
      rw [Sparse.head]
      simp
    simp only [he,Fintype.expect_const,weights,List.length_nil,List.ofFn_zero,
      PhaseSum.weight,PhaseSum.walk,PhaseSum.finish]
  | cons o bs ih =>
    obtain ⟨rfl,ht⟩ := List.forall_mem_cons.mp hb
    refine (Logged.cons_mean (m := (op::bs).length) (fun u =>
      flag (a + total (issued t k f (op::op::bs) u) q = z))).trans ?_
    have hw : weights q = row (q (Fin.succ (0 : Fin (op::bs).length))) ::
        weights (Fin.tail q) :=
      List.ofFn_succ (f := fun j : Fin (bs.length+1) => row (q j.succ))
    rw [hw,PhaseSum.weight,PhaseSum.walk,PhaseSum.step]
    refine Finset.expect_congr rfl fun u _ => ?_
    simp only [split,←add_assoc]
    rw [ih (Sparse.next t k f op u) ht (Fin.tail q) (a + row (q 0) (Hybrid.query f op)),push]
    rfl
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
