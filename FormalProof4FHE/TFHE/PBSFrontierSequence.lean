module
public import FormalProof4FHE.TFHE.PBSFrontierAppend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

variable (tail : List Op)

/-- The prefix may have arbitrary wiring. Each later instruction
reads the previous result and any other register, including itself. -/
theorem suffix69 (hc : continues tail) (hh : (graph n os).Nodup)
    (hp : os.length ≤ 1912) (hn : (tail++os).length ≤ 5176) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 (tail++os))) ≤
      (tail++os).length * (1/2^40) := by
  obtain ⟨hu,hf⟩ := extend os hc hh (small os (b := 2304) hp)
  exact per69 bits t rows _ hu hf hn

theorem suffix55 (hc : continues tail) (hh : (graph n os).Nodup)
    (hp : os.length ≤ 1865) (hn : (tail++os).length ≤ 5117) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 (tail++os))) ≤ 1/2^40 := by
  obtain ⟨hu,hf⟩ := extend os hc hh (small os (b := 2252) hp)
  exact joint55 bits t rows _ hu hf hn

theorem linked_profile (hl : Fiber.linked os) :
    (graph n os).Nodup ∧ fits G 0 0 := by
  induction os with
  | nil =>
    exact ⟨List.nodup_nil,small [] le_rfl⟩
  | cons a l ih =>
    obtain ⟨h,h'⟩ := ih hl.2
    have he : ∀ y ∈ graph n l, y.1 < (Chronology.edge n l.length a).1 := by
      rcases hl.1 with rfl | ha
      · simp [graph]
      exact after l a ha n
    rw [graph,List.nodup_cons,List.toFinset_cons]
    exact ⟨⟨fun ha => lt_irrefl _ (he _ ha),h⟩,
      insert _ _ (fun y hy => he y (List.mem_toFinset.mp hy)) h'⟩

theorem by_linked (hl : Fiber.linked C) (hn : (C).length ≤ 5117) :
    known n (o::os) := by
  refine by_path _ (Or.inl (Or.inl ⟨hn,?_⟩))
  exact monotone _ (linked_profile (n := n) _ hl).2 (Nat.zero_le _) (Nat.zero_le _)
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
