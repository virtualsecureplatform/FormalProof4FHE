module
public import FormalProof4FHE.TFHE.PBSPrefixRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

open Sparse (issued)
variable {n : ℕ} (C : (Fin n → Vector) → Fin n → Cipher)
variable (l j : Fin n)

theorem failing (hv : Sparse.fed t k C l j) (hh : j.val < 5145) :
    (𝔼 u, flag (¬step (C u) j)) ≤ Sparse.rate σ t T R 2604 := by
  rw [Sparse.average_one _ l]
  refine Finset.expect_le Finset.univ_nonempty fun u _ => ?_
  obtain ⟨reuse,p,a,ha⟩ := hv u
  refine le_trans ?_ (hit σ t T reuse p R a 2604 (targets (C u) j 5144)
    ((length _ _ _).trans room))
  refine Finset.expect_le_expect fun v _ => monoFlag fun h => ?_
  have ht := listed _ _ 5144 (by omega : j.val ≤ 5144) h
  rw [(ha v).1,targets,stable _ _ (ha v).2] at ht
  exact ht

def lost (cs : Fin n → Cipher) :=
  ∃ j : Fin n, j.val ≠ 0 ∧ j.val < 5145 ∧ ¬step cs j

theorem run (hl : Fiber.linked bs.reverse) :
    (𝔼 u, flag (lost (issued t k f bs u))) ≤ bs.length * Sparse.rate σ t T R 2604 := by
  let P := fun (j : Fin bs.length) u => j.val ≠ 0 ∧ j.val < 5145 ∧ ¬step (issued t k f bs u) j
  have hh (i : Fin bs.length) : (𝔼 u, flag (P i u)) ≤ Sparse.rate σ t T R 2604 := by
    by_cases hi : i.val ≠ 0 ∧ i.val < 5145
    · let a : Fin bs.length := ⟨i.val-1,by omega⟩
      have he : a.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi.1)
      refine le_trans ?_ (failing t k (issued t k f bs) a i
        (Sparse.fed_linked t k f bs hl _ _ he) hi.2)
      exact Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2.2
    refine Finset.expect_le Finset.univ_nonempty fun u _ => ?_
    rw [flag_false (show ¬ P i u from fun h => hi ⟨h.1,h.2.1⟩)]
    exact Real.sqrt_nonneg _
  have hu := Four.sum_bound P hh
  rw [Fintype.card_fin] at hu
  exact hu
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
