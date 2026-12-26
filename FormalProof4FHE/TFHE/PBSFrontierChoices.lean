module
public import FormalProof4FHE.TFHE.PBSFrontierExpression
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

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

def path : Price := ⟨1865,2252,55,5117⟩
def wide : Price := ⟨1876,2264,52,5111⟩

theorem path_ok : path.valid 40 (1/2^50) :=
  ⟨⟨plan55,by decide⟩,by decide +kernel⟩

theorem wide_ok : wide.valid 40 (1/2^50) :=
  ⟨⟨plan52,by decide⟩,by decide +kernel⟩

def known (n : ℕ) (l : List Op) := checked n 40 (1/2^50) l

theorem by_path (h : someOrder path n os) : known n os := allows path_ok h
theorem by_wide (h : someOrder wide n os) : known n os := allows wide_ok h

theorem by_size (h : (C).length ≤ 2263) : known n (o::os) :=
  from_count wide_ok (h.trans (by decide)) (Nat.succ_le_succ h)

theorem by_nodes (h : (nodes T).length ≤ 4138) :
    known n (o::os) :=
  from_nodes os o wide_ok (K := 2070) (r := 90) h (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem by_depth (h : Layer.depth (o::os) 0 ≤ 12) : known n (o::os) :=
  by_nodes os o ((shallow os o h).trans (by decide))

theorem by_taper (h : Leaf.tapered (graph n C).toFinset 1865)
    (hn : (C).length ≤ 5117) : known n (o::os) :=
  by_path _ (Or.inl (Or.inl ⟨hn,tapered _ h⟩))

theorem step50 (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hk : known n (o::os)) :
    (F) (o::os) ≤ (F) os + 1/2^40 := by
  have hc : Charge.Fee d ((1/2^p:ℚ):ℝ) := by
    push_cast
    exact Charge.hybrid H
  exact advance bits t d rows os o hc
    (relaxing _ (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hp)) hk)
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
