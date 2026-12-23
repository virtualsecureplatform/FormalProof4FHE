module
public import FormalProof4FHE.TFHE.PBSRevisitIncident
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

def either (n : ℕ) (a : Key) (z : Frame) :=
  incident t z n false a ∨ incident t z n true a

theorem either_le (n : ℕ) : mass μ (either t n) ≤ 1/2^105 := by
  rw [from_keys]
  refine Finset.expect_le Finset.univ_nonempty fun z _ => ?_
  refine (measureReal_union_le _ _).trans ?_
  exact (add_le_add (small rows t z n false) (small rows t z n true)).trans (by norm_num)

variable (a : Key)

theorem earlier {n m : ℕ} (h : clear t z n a) (hle : m ≤ n) : clear t z m a :=
  Signed.earlier_clear _ _ _ _ n m h hle

theorem advance (n : ℕ) (i : Bool) (ha : ActiveKey (secret a.1))
    (hc : clear t z (n+2) a) (hg : ¬heavy a) (he : ¬either t n a z)
    (hi : Backward.fits t 55 a (stage t z a (n+1)) i) :
    Backward.fits t 55 a (stage t z a (n+2)) (Gate.nand.truth i i) := by
  by_contra hn
  have hf : incident t z n i a := by
    let f := seed t z a.1 a.2.1 a.2.2.2
    rw [clear,chain_step] at hc
    have hp := FourStep.pin_of_clear (secret a.1) t f a.2 (chain (n+1)) 0 hc.2
    have hj := FourStep.alone (secret a.1) t f a.2 _ 0 hp
    simp only [Backward.fits,← replay t z a,root_step t z _ _ _ (n+1)] at hi hn
    exact ⟨ha,hg,hi,hi,hn,Signed.current _ _ _ _ _ _ hc.1,
      Or.inr ⟨hj,Or.inl rfl⟩⟩
  exact he (by cases i;exact Or.inl hf;exact Or.inr hf)

def excess (n : ℕ) (a : Key) (z : Frame) := ∃ j < n, either t j a z

theorem excess_le (n : ℕ) : mass μ (excess t n) ≤ n * (1/2^105) := by
  induction n with
  | zero =>
    have he (z : Frame) : {a | excess t 0 a z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_,h,_⟩ => by omega
    rw [from_keys]
    simp only [he,measureReal_empty,Fintype.expect_const,Nat.cast_zero,zero_mul,le_rfl]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine le_trans ?_ (add_le_add ih (either_le rows t n))
    apply add rows
    rintro a z ⟨j,hj,h⟩
    rcases (show j ≤ n by omega).eq_or_lt with rfl|hj
    · exact Or.inr h
    exact Or.inl ⟨j,hj,h⟩
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
