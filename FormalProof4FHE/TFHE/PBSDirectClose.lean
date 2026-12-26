module
public import FormalProof4FHE.TFHE.PBSDirectGadget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

theorem repeated (q : Record) (h : q.current ∈ q.prior) : ¬ Free q := by
  rintro ⟨d,hp,hc⟩
  exact zero_ne_one ((hp _ h).symm.trans hc)

private theorem splitFlag (P A B : Prop) : flag (A ∨ B) ≤ flag (P ∧ A) + flag (¬¬P ∧ B) + flag (¬P ∧ (A ∨ B)) := by
  by_cases hp : P <;> by_cases ha : A <;> by_cases hb : B <;> norm_num [flag,hp,ha,hb]

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Tree)

def rounding (R : RingTape) (W : SwitchMasks) :=
  largeSwitch (withRing s R) t r a b W ∨ issue (current s t r a b R W) R

/-- A joint bound, without normalization by the probability of passing
the linear test. The remainder counts only actual rounding exceptions. -/
theorem rounding_bound (hk : FitsKey joint s) :
    (𝔼 R, 𝔼 W, flag (rounding s t r a b R W)) ≤
      5121/2^53 + 𝔼 R, 𝔼 W, flag (gap s t r a b R W ∧ rounding s t r a b R W) := by
  let f := fun R W => flag (Free (record (withRing s R) t r a b W) ∧
    largeSwitch (withRing s R) t r a b W)
  let g := fun R W => flag (¬ gap s t r a b R W ∧ issue (current s t r a b R W) R)
  let u := fun R W => flag (gap s t r a b R W ∧ rounding s t r a b R W)
  have hf : (𝔼 R, 𝔼 W, f R W) ≤ 1/2^53 :=
    Finset.expect_le Finset.univ_nonempty fun R _ => signed (withRing s R) t r a b
  refine le_trans (b := 𝔼 R, 𝔼 W, (f R W + g R W + u R W)) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    apply Finset.expect_le_expect
    intro W _
    exact splitFlag _ _ _
  simp only [Finset.expect_add_distrib]
  exact add_le_add_left ((add_le_add hf (gadget s t r a b hk)).trans (by norm_num)) _
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
