module
public import FormalProof4FHE.TFHE.PBSStrataBlock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Strata
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Narrow (sourceAt regular prepared abnormal rate budget rank)
open Grouped (ready high low uses targets)
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (a l : ℕ)

theorem charge {h : ℕ} (hs : orderedEdges s) (hv : prepared v s)
    (ht : 63 ≤ l) (hu : (low s a).card + l + 2*(h + (high s a).card + 11) ≤ 2687) :
    (𝔼 R, 𝔼 z, flag (regular v (high s a) a l R z ∧ uses a v (high s a) (low s a) R z)) ≤
      1/2^h := by
  let w := low s a
  let T := (high s a).powerset
  let P := fun (i : ↥T) R z => i.val.Nonempty ∧ v.ok R z a ∧ regular v i.val a l R z ∧
    edgesum i.val (v.get R z) ∈ targets w (v.get R z)
  have hp (i : ↥T) : (𝔼 R, 𝔼 z, flag (P i R z)) ≤ 1/2^(h+(high s a).card) := by
    by_cases hn : i.val.Nonempty
    · have hi := Finset.mem_powerset.mp i.property
      have hg (p) (hh : p ∈ i.val) := (Finset.mem_filter.mp (hi hh))
      simp only [P,hn,true_and]
      exact with_cut v i.val w a l ht hu (fun p hh => hs p (Finset.mem_filter.mp hh).1)
        (fun p hh => (Finset.mem_filter.mp hh).2) (fun p hh => hs p (hg p hh).1) hn
        (fun p hh => (hg p hh).2) (fun p hh => hv p (hg p hh).1)
    simp only [P,hn,false_and,flag_false (fun h : False => h),Fintype.expect_const]
    positivity
  refine le_trans (b := 𝔼 R, 𝔼 z, ∑ i, flag (P i R z)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      le_trans (monoFlag ?_) (union_flags _)
    rintro ⟨hr,u,hu,hn,hg,he⟩
    exact ⟨⟨u,Finset.mem_powerset.mpr hu⟩,hn,hg,fun e he => hr e (hu he),he⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hp i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    show T.card = 2^(high s a).card from Finset.card_powerset _,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,mul_one_div]
  field_simp
  exact le_rfl
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
