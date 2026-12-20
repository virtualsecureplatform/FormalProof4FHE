module
public import FormalProof4FHE.TFHE.PBSRelabelPrimary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Relabel
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
section
open Chronology (graph)
variable {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
variable (s : Finset Op)

variable (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)
variable (os : List Op)
local notation "V" => Chronology.trace bits k t e r
local notation "D" => trace σ (V os)

local notation "G" => List.toFinset (Chronology.graph n os)

theorem count (h : (graph n os).Nodup) {b : ℝ} (hc : Leaf.budget (image σ G) b) :
    (𝔼 R, 𝔼 z : Chronology.Masks n, flag (Fiber.broke bits t os (k,(z.1,e),R,z.2,r))) ≤ b := by
  have hh (p) (hp : p ∈ G) := Chronology.graph_ok n os p (List.mem_toFinset.mp hp)
  have hs : orderedEdges G := fun p hp => (hh _ hp).1
  have hu (p) (hp : p ∈ image σ G) : p.1 < n+1+os.length := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    by_cases hq' : q.1 < n+1
    · exact (limit σ q (hs q hq) hq').trans_le (Nat.le_add_right _ _)
    rw [fixed σ q (hs q hq) (not_lt.mp hq')]
    exact (Nat.lt_succ_self _).trans (hh q hq).2
  refine le_trans ?_ (Leaf.transfer D (image σ G) (sorted σ G) hu
    (available σ bits k t e r os) hc)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
    monoFlag fun hx => witnessed σ G (V os) hs R z (fun j hj => (base bits k t e r os R z j hj).2) ?_
  exact Padded.detect bits k t e r os h R z hx
end
section
variable {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

open Chronology (graph)
local notation "G" => List.toFinset (graph n os)

theorem rank (h : (graph n os).Nodup) {b : ℝ} (hb : 0 ≤ b) (hc : Leaf.budget (image σ G) b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ b := by
  apply Gates.average _ _ hb
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => Fiber.broke bits t os (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ hb
  rintro ⟨e,r⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have hu := count σ bits k t e r os h hc
  simp only [Chronology.Masks,← Finset.univ_product_univ,Finset.expect_product] at hu ⊢
  rw [Finset.expect_comm] at hu
  exact hu
end
end Circuit.Relabel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
