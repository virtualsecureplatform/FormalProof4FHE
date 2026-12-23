module
public import FormalProof4FHE.TFHE.PBSGroupedSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (a : ℕ)

def ready := ∀ p ∈ s, Available v p.1 ∧ Available v p.2

theorem charge {h : ℕ} (hs : orderedEdges s) (hv : ready v s)
    (hu : (low s a).card ≤ 2*h) (hc : (low s a).card ≤ h+678) :
    (𝔼 R, 𝔼 z, flag (uses a v (high s a) (low s a) R z)) ≤
      2^((high s a).card + h)/2^637 := by
  let w := low s a
  let T := (high s a).powerset
  let P := fun (i : ↥T) R z => i.val.Nonempty ∧ v.ok R z a ∧
    edgesum i.val (v.get R z) ∈ targets w (v.get R z)
  have hp (i : ↥T) : (𝔼 R, 𝔼 z, flag (P i R z)) ≤ 2^h/2^637 := by
    by_cases hn : i.val.Nonempty
    · have hi := Finset.mem_powerset.mp i.property
      have hg (p) (hh : p ∈ i.val) := (Finset.mem_filter.mp (hi hh))
      simp only [P,hn,true_and]
      exact block v i.val w a hu hc (fun p hh => hs p (Finset.mem_filter.mp hh).1)
        (fun p hh => (Finset.mem_filter.mp hh).2) (fun p hh => hs p (hg p hh).1) hn
        (fun p hh => (hg p hh).2) (fun p hh => hv p (hg p hh).1)
    simp only [P,hn,false_and,flag_false (fun h : False => h),Fintype.expect_const]
    positivity
  refine le_trans (b := 𝔼 R, 𝔼 z, ∑ i, flag (P i R z)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      le_trans (monoFlag ?_) (union_flags _)
    rintro ⟨u,hu,hg⟩
    exact ⟨⟨u,Finset.mem_powerset.mpr hu⟩,hg⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hp i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    show T.card = 2^(high s a).card from Finset.card_powerset _,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,mul_div_assoc]
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
