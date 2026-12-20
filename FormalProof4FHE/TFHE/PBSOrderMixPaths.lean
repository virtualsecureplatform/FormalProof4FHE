module
public import FormalProof4FHE.TFHE.PBSOrderMixFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (WordPair Alphabet letter)
open ShuffleSum (preimage disp fibres)
variable (L U : List Z) (z : WordPair) (a : Z)

/-- Ways to realize one pair of switch-slot sums at one digit position. -/
def paths : List Z → WordPair → ℕ
  | [], t => if t = 0 then 1 else 0
  | b::B, t => ∑ i, paths B (t - letter b i)

theorem counts {r : ℕ} (V : Fin r → Z) :
    (preimage (letter ∘ V) z).card = paths (List.ofFn V) z := by
  induction r generalizing z with
  | zero =>
    by_cases h : z = 0
    · simp [h,preimage,disp,paths]
    simp [h,Ne.symm h,preimage,disp,paths]
  | succ r ih =>
    have he : letter ∘ V = Fin.cons (letter (V 0)) (fun i : Fin r => letter (V i.succ)) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,ShuffleSum.counts,List.ofFn_succ,paths]
    exact Finset.sum_congr rfl fun i _ => ih _ (fun j => V j.succ)

theorem bounded {r M : ℕ} (V : Fin r → Z)
    (h : ∀ t, paths (List.ofFn V) t ≤ M) : fibres (letter ∘ V) M :=
  fun t => (counts t V).trans_le (h t)

def act (z : WordPair) := (a*z.1, a*z.2)

theorem shift (b : Z) (i : Alphabet) : act a (z - letter b i) =
    act a z - letter (a*b) i := by
  cases z
  simp only [act,letter,Prod.mk_sub_mk,mul_sub,mul_assoc]

theorem zero (h : ∀ b ∈ L, a*b=0) (hz : act a z ≠ 0) :
    paths L z = 0 := by
  induction L generalizing z with
  | nil => rw [paths];exact ite_eq_right (fun hh => hz (by simp [hh,act]))
  | cons b L ih =>
    rw [paths]
    apply Finset.sum_eq_zero
    intro i _
    apply ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [shift,h _ List.mem_cons_self]
    simpa only [letter,zero_mul,
      show ((0:Z),(0:Z))=(0:WordPair) from rfl,sub_zero] using hz
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
