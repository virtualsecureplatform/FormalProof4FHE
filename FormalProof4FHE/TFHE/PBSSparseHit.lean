module
public import FormalProof4FHE.TFHE.PBSPairPooled
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

open Harmonic (requests)
variable {n : ℕ} (C : (Fin n → Vector) → Fin n → Cipher)
variable (l j : Fin n) (b m : ℕ)

theorem average_one {n : ℕ} (g : (Fin n → Vector) → ℝ) (i : Fin n) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 u, g (Function.update x i u) := by
  have h := Padded.vary (α := fun _ => Vector) i
    (fun x u => g (Function.update x i u)) (by
      intro x u v
      rw [Function.update_idem])
  simpa only [Function.update_eq_self] using h

theorem hit (hv : fed t k C l j) (hc : (earlier j b).card ≤ 2^Pair.room m) :
    (𝔼 u, flag (matchAt (C u) j b)) ≤ rate σ t T R m := by
  rw [average_one _ l]
  refine Finset.expect_le Finset.univ_nonempty fun u _ => ?_
  obtain ⟨reuse,p,a,ha⟩ := hv u
  let A := menus (C u) j b
  refine le_trans ?_ (Pair.pooled σ t T reuse p R a m A
    ((menu_size (C u) j b).trans hc))
  refine Finset.expect_le_expect fun v _ => monoFlag ?_
  rw [member,(ha v).1,earlier_only _ _ _ (ha v).2]
  exact id

def later (cs : Fin n → Cipher) (b : ℕ) :=
  ∃ j : Fin n, j.val ≠ 0 ∧ matchAt cs j b

theorem separate {cs : Fin n → Cipher}
    (h : small cs b) (ha : ∀ j : Fin n, j.val = 0 → active (cs j)) :
    later cs b := by
  obtain ⟨j,hj⟩ := latest _ _ h
  exact ⟨j,fun he => first cs j b he hj (ha _ he),hj⟩

theorem run (hl : Fiber.linked bs.reverse)
    (hc : ∀ j : Fin bs.length, (earlier j b).card ≤ 2^Pair.room m) :
    (𝔼 u, flag (later (issued t k f bs u) b)) ≤ bs.length * rate σ t T R m := by
  let P := fun j u => j.val ≠ 0 ∧ matchAt (issued t k f bs u) j b
  have hh (i : Fin bs.length) : (𝔼 u, flag (P i u)) ≤ rate σ t T R m := by
    by_cases hi : i.val = 0
    · simp [P,hi]
      exact Real.sqrt_nonneg _
    let a : Fin bs.length := ⟨i.val-1,by omega⟩
    have he : a.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
    refine le_trans ?_ (hit t k (issued t k f bs) a i b m
      (fed_linked t k f bs hl _ _ he) (hc _))
    exact Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2
  have hu := Four.sum_bound P hh
  rw [Fintype.card_fin] at hu
  exact hu
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
