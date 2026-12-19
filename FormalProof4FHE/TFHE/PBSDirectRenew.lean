module
public import FormalProof4FHE.TFHE.PBSDirectRadius
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

variable (s : Setup stock) (t : Twiddles) (x : Tape stock) (a b : Tree) (i j : Bool)
  (R : RingTape) (W : SwitchMasks)

def inside (ct : Cipher) (v : Bool) :=
  Within (Native.phase s ct) (encodeWord v) (1/((42:ℕ):ℝ))

def failure :=
  inside s (run (withRing s R) t (raw x) W a) i ∧
  inside s (run (withRing s R) t (raw x) W b) j ∧
  ¬ inside s (run (withRing s R) t (raw x) W (.gate a b)) (Gate.nand.truth i j)

def rowsBad (hk : FitsKey joint s) :=
  rowException (program s t R W hk (query (withRing s R) t (raw x) a b W)).noise x

theorem reduction (hk : FitsKey joint s) (hx : x none = 0)
    (hf : failure s t x a b i j R W) :
    rounding s t (raw x) a b R W ∨ rowsBad s t x a b R W hk := by
  obtain ⟨hl,hy,hf⟩ := hf
  by_contra! h
  obtain ⟨hs,hg⟩ := not_or.mp h.1
  have hi := Native.gate_margin (d := 42) .nand hl hy
  have hin : Within (Native.phase s (query (withRing s R) t (raw x) a b W))
      (Gate.nand.center i j) (2/42) := by
    simpa only [query,show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat] using hi
  have hsw := not_not.mp (show ¬ ¬ _ from hs)
  unfold addr at hsw
  rw [raw_eq x hx] at hsw
  have hgd := lt_of_not_ge fun hn => hg (Or.inl hn)
  unfold current at hgd
  rw [score_eq s t R W x hx _ hk] at hgd
  have hw := radius i j ((program s t R W hk _).toLookup admissible) admissible x
    hin h.2 hsw hgd
  apply hf
  unfold inside
  rw [run]
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  apply (Native.close_congr (hc _)).mp
  rw [output_eq s t R W x hx _ _ hk,Nat.cast_ofNat]
  exact hw

private theorem unionFlag {P A B : Prop} (h : P → A ∨ B) :
    flag P ≤ flag A + flag B := by
  by_cases hp : P
  · rw [flag_true hp]
    rcases h hp with ha | hb
    · rw [flag_true ha]; exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [flag_true hb]; exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_false hp]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)

def remainder (hk : FitsKey joint s) :=
  (𝔼 R, 𝔼 W, flag (gap s t (raw x) a b R W ∧ rounding s t (raw x) a b R W)) +
  (𝔼 R, 𝔼 W, flag (rowsBad s t x a b R W hk))

/-- For any fixed primitive row tape, averaging over the two shared mask tables.
The remainder still needs a tail bound under primitive sampling. -/
theorem renewal (hk : FitsKey joint s) (hx : x none = 0) :
    (𝔼 R, 𝔼 W, flag (failure s t x a b i j R W)) ≤
    5121/2^53 + remainder s t x a b hk := by
  refine le_trans (b := 𝔼 R, 𝔼 W, (flag (rounding s t (raw x) a b R W) +
    flag (rowsBad s t x a b R W hk))) ?_ ?_
  · exact Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ =>
      unionFlag (reduction s t x a b i j R W hk hx)
  simp only [Finset.expect_add_distrib,remainder,← add_assoc]
  exact add_le_add_left (rounding_bound s t (raw x) a b hk) _

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
