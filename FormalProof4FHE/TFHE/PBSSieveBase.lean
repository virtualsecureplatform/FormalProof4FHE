module
public import FormalProof4FHE.TFHE.PBSFrontierPrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

/-- A prefix covered as a whole. -/
def covered (n : ℕ) (l : List Op) :=
  (Cone.distinct n l).length ≤ 2299 ∨
    (l.length ≤ 5176 ∧ (Chronology.graph n l).Nodup ∧
      Frontier.fits (Chronology.graph n l).toFinset 1912 2304) ∨ 2^40 ≤ l.length

theorem linked (h : Fiber.linked os) (hg : os.length ≤ 5176) : covered n os := by
  obtain ⟨hn,hf⟩ := Frontier.linked_profile (n := n) os h
  exact Or.inr (Or.inl ⟨hg,hn,Frontier.monotone _ hf (Nat.zero_le _) (Nat.zero_le _)⟩)

theorem small (h : os.length ≤ 2299) : covered n os :=
  Or.inl ((Chronology.size n os).trans h)

theorem reset (hd : 42 ≤ d) (hu : d ≤ 69) (h : covered n os) :
    (F) os ≤ (U) os := by
  rcases h with h | ⟨hg,h,hf⟩ | h
  · refine (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 80) os)).trans ?_
    exact (Frontier.per80 bits t rows os h).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))
  · exact (measureReal_mono (Margin.shrink bits t hd hu os)).trans
      (Frontier.per69 bits t rows os h hf hg)
  refine (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans ?_
  change _ ≤ (os.length:ℝ) * (1/2^40)
  rw [probReal_univ,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

/-- Every gate outside this region can be charged structurally. -/
def openGate (n : ℕ) (l : List Op) := ¬covered n l ∧ ¬Frontier.known n l

theorem requirements (h : openGate n (o::os)) :
    2299 < (Cone.distinct n (o::os)).length ∧ (o::os).length < 2^40 ∧
    12 < Layer.depth (o::os) 0 ∧
    4138 < (Expansion.nodes (Expansion.expr n (o::os) 0)).length ∧
    2263 < (Cone.slice n (o::os) [0]).code.length := by
  refine ⟨lt_of_not_ge fun hx => h.1 (Or.inl hx),lt_of_not_ge fun hx => h.1 (Or.inr (Or.inr hx)),
    lt_of_not_ge fun hx => h.2 (Frontier.by_depth os o hx),?_,?_⟩
  · exact lt_of_not_ge fun hx => h.2 (Frontier.by_nodes os o hx)
  exact lt_of_not_ge fun hx => h.2 (Frontier.by_size os o hx)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
