module
public import FormalProof4FHE.TFHE.PBSSparseLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (bs : List Op) (b m h : ℕ)
set_option exponentiation.threshold 18000

open scoped Classical
variable (cs : Fin n → Cipher)

/-- Sum only over modes with support strictly larger than b. -/
def weight := ∑ k ∈ (Harmonic.residual (Harmonic.requests cs)).filter
    (fun k => b < (supp k).card), Chord.product k

def high := (n:ℝ) / 2^(n+52) < weight b cs

theorem agree (h : ¬ small cs b) : weight b cs = Chord.weight cs := by
  unfold weight Chord.weight
  rw [Finset.filter_true_of_mem]
  exact fun k hk => lt_of_not_ge fun hc => h ⟨k,hk,hc⟩

theorem split_flag :
    flag (¬Chord.ready cs 41) ≤ flag (small cs b) + flag (high b cs) := by
  apply flag_union
  intro h
  refine or_iff_not_imp_left.mpr fun hs => ?_
  rw [high,agree b cs hs]
  exact lt_of_not_ge h

def heavy (os : List Op) := Hybrid.mean rows fun a : Hybrid.Base n =>
  𝔼 u, flag (high b (issued t a.1 (Hybrid.input bits a) os.reverse u))

theorem restrict (d : ℕ) (os : List Op) :
    Logged.remainder t d bits rows os (Logged.tolerance os.length 41) ≤
      risk rows bits t os b + heavy rows bits t b os := by
  unfold Logged.remainder risk heavy
  rw [←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun a => (Chord.missing_le t d bits os a).trans ?_
  rw [←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun u _ => split_flag b _
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
