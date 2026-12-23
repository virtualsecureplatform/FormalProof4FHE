module
public import FormalProof4FHE.TFHE.PBSPreciseOutput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

def large (s : Setup stock) (d : ℕ) (p : Trial) (R : RingTape) (r : RowWords) :=
  ∀ x : Tape stock, x none = 0 → raw x = r →
    residual s d ≤ |brValue p R x + Direct.score p R|

theorem rotate (d : ℕ) (h : Aggregate.misses s t R r a b i j W d)
    (hn : Near i j (current s t r a b R W).addr.index) :
    large s d (current s t r a b R W) R r := by
  intro x hx hr
  apply le_of_not_gt
  intro hb
  rw [addr_eq s t R W r a b x hx hr] at hn
  have hp : current s t r a b R W = trial S t (raw x) (query S t r a b W) W := by rw [hr]; rfl
  rw [hp] at hb
  rw [← actual_sum s t R W x hx] at hb
  rw [score_eq s t R W x hx _] at hb
  let m := program s t R W (query S t r a b W)
  have hw := output_at s d _ _ (m.toLookup admissible) admissible x hn hb
  apply h.2.2
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  unfold Aggregate.close
  apply (Native.close_congr (hc _)).mp
  have he : readPhase s (run S t r W (.gate a b)) = (m.toLookup admissible).word x := by
    have ht := output_eq s t R W x hx (run S t r W a) (run S t r W b)
    rw [hr] at ht
    exact ht
  rw [he]
  exact hw
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
