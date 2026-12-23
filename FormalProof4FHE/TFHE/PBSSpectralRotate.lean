module
public import FormalProof4FHE.TFHE.PBSSpectralOutput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

def large (s : Setup stock) (d : ℕ) (p : Trial) (R : RingTape) (r : RowWords) :=
  ∀ x : Tape stock, x none = 0 → raw x = r → within p R →
    residual s d ≤ |brValue p R x + Direct.score p R|

theorem rotate (d : ℕ) (h : Aggregate.misses s t R r a b i j W d)
    (hg : ¬heavy s R)
    (hn : Near i j (current s t r a b R W).addr.index) :
    large s d (current s t r a b R W) R r := by
  intro x hx hr hd
  apply le_of_not_gt
  intro hb
  rw [Precise.addr_eq s t R W r a b x hx hr] at hn
  have hp : current s t r a b R W = trial S t (raw x) (query S t r a b W) W := by rw [hr]; rfl
  rw [hp] at hb hd
  rw [← Precise.actual_sum s t R W x hx] at hb
  rw [Precise.score_eq s t R W x hx _] at hb
  let m := Precise.program s t R W (query S t r a b W)
  have hv : |∑ i, ((m.noise.rotation x).backend i:ℝ)| ≤ cap s := by
    let ct := query S t r a b W
    have h₁ : within (trial S t (raw x) ct W) R := hd
    unfold within trial at h₁
    rw [raw_eq x hx] at h₁
    exact sum (loaded s ct W) t R (words x) (Native.phase s ct) positive hg h₁
  have hw := output_at s d _ _ (m.toLookup admissible) admissible x hn hv hb
  apply h.2.2
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  unfold Aggregate.close
  apply (Native.close_congr (hc _)).mp
  have he : readPhase s (run S t r W (.gate a b)) = (m.toLookup admissible).word x := by
    have ht := Precise.output_eq s t R W x hx (run S t r W a) (run S t r W b)
    rw [hr] at ht
    exact ht
  rw [he]
  exact hw
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
