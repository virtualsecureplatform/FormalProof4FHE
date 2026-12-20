module
public import FormalProof4FHE.TFHE.PBSGreedyTape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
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
set_option exponentiation.threshold 18000

theorem earlier {cs ds : Fin n → Cipher} (h : ∀ i, i < j → cs i = ds i) :
    prior cs (picked cs j.val) = prior ds (picked ds j.val) := by
  unfold prior
  rw [←picked_eq cs j.val j.isLt.le h]
  exact List.map_congr_left fun i hi => h i (past cs _ i (Finset.mem_toList.mp hi))

theorem fresh (h : cool σ t T R) (hv : Sparse.fed t k C l j) (u : Fin n → Vector) :
    (𝔼 v, flag (stalled (C (Function.update u l v)) j)) ≤ 3/8 * slack j.val := by
  obtain ⟨reuse,p,a,ha⟩ := hv u
  let L := prior (C u) (picked (C u) j.val)
  have hh (v) : prior (C (Function.update u l v)) (picked (C (Function.update u l v)) j.val)
      = L := earlier _ (ha v).2
  by_cases hl : L.length < 5268
  · refine le_trans ?_ (hit σ t T reuse p R a h j.val L hl ((size _ _).trans_le (len _ _)))
    refine Finset.expect_le_expect fun v _ => monoFlag fun he => ?_
    have hx := he.2.2
    rw [usable,hh,(ha v).1] at hx
    exact listed _ hx
  refine Finset.expect_le Finset.univ_nonempty fun v _ => ?_
  have hn : ¬stalled (C (Function.update u l v)) j := by
    intro hx
    apply hl
    rw [←hh v,size]
    exact hx.2.1
  rw [flag_false hn]
  unfold slack
  positivity

def charge (m : ℕ) := 1 + (3/2) * slack m

theorem rate (h : cool σ t T R) (hv : Sparse.fed t k C l j) (u : Fin n → Vector) :
    (𝔼 v, factor (C (Function.update u l v)) j) ≤ charge j.val := by
  simp only [factor,Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect]
  unfold charge
  linarith only [fresh t k C l j h hv u]
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
