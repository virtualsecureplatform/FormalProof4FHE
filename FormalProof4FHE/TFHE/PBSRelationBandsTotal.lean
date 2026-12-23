module
public import FormalProof4FHE.TFHE.PBSRelationBandsCard
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RelationBands
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
open Quarter (scale price grid scale_pos remainder)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

theorem bands (d : ℕ) :
    Quarter.price ((Finset.range d).biUnion (band cs)) ≤ d * threshold n := by
  induction d with
  | zero => simp [Quarter.price]
  | succ d ih =>
    rw [Finset.range_add_one,Finset.biUnion_insert,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (Quarter.plus _ _).trans (add_le_add (charge cs d) ih)

theorem paid_le : Quarter.price (paid cs) ≤ 17 * threshold n := by
  simpa only [paid,Nat.cast_ofNat] using bands cs 17

theorem remaining (hq : q ∈ unpaid cs) :
    q ∈ Harmonic.residual (requests cs) ∧
      ∀ d : ℕ, d ≤ 16 → Quarter.grid d q → scale q < limit cs d := by
  obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hq
  refine ⟨hr,?_⟩
  intro d hd hg
  refine lt_of_not_ge fun hn => hp ?_
  exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),
    Finset.mem_filter.mpr ⟨hr,hg,hn⟩⟩

def heavy := threshold n < Quarter.price (unpaid cs)

theorem narrow (h : ¬Greedy.short cs) (hn : n ≤ 5517) (hq : q ∈ unpaid cs)
    (d : ℕ) (hd : d ≤ 16) (hg : Quarter.grid d q) :
    scale q < 2^(d*249+999) := by
  have ht : Greedy.gaps cs ≤ 249 := by
    unfold Greedy.gaps
    unfold Greedy.short at h
    omega
  exact ((remaining cs q hq).2 d hd hg).trans_le (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add (Nat.mul_le_mul_left d ht) (small_pad hn)))
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
