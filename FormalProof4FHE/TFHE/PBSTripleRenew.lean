module
public import FormalProof4FHE.TFHE.PBSTripleTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple

variable (s : Setup stock) (t : Twiddles) (x : Tape stock) (a b : Child) (reuse : Bool)
variable (i j : Bool) (R : RingTape) (w : Draw3)

def missed :=
  let z := pair (withRing s R) t (raw x) a b reuse w
  inside s z.1 i ∧ inside s z.2 j ∧
    ¬ inside s (nand (withRing s R) w.2.2 t (raw x) z.1 z.2) (Gate.nand.truth i j)

def rowTail (hk : FitsKey joint s) :=
  rowException (program s t R w.2.2 hk (parent (withRing s R) t (raw x) a b reuse w)).noise x

def exceptional (hk : FitsKey joint s) :=
  missed s t x a b reuse i j R w ∧
    (¬ live (withRing s R) t (raw x) a b reuse w ∨ rowTail s t x a b reuse R w hk)

private theorem union3 {F P A B C : Prop} (h : F → (A ∨ B) ∨ C) :
    flag F ≤ flag (P ∧ A) + flag (P ∧ B) + flag (F ∧ (¬ P ∨ C)) := by
  by_cases f : F
  · rw [flag_true f]
    by_cases e : ¬ P ∨ C
    · rw [flag_true (And.intro f e)]
      exact le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _))
    push Not at e
    apply le_add_of_le_of_nonneg _ (flag_nonneg _)
    rcases (h f).resolve_right e.2 with ha|hb
    · rw [flag_true (And.intro e.1 ha)]
      exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [flag_true (And.intro e.1 hb)]
      exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_false f]
  exact add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)

theorem split (hk : FitsKey joint s) (hx : x none = 0) :
    flag (missed s t x a b reuse i j R w) ≤
    flag (live (withRing s R) t (raw x) a b reuse w ∧ switchBad (withRing s R) t (raw x) a b reuse w) +
    flag (live (withRing s R) t (raw x) a b reuse w ∧ issue (now s t (raw x) a b reuse R w) R) +
    flag (exceptional s t x a b reuse i j R w hk) := by
  unfold exceptional
  apply union3
  let z := pair (withRing s R) t (raw x) a b reuse w
  exact reduction s t x (.leaf z.1) (.leaf z.2) i j R w.2.2 hk hx

theorem renewal (hk : FitsKey joint s) (hx : x none = 0) :
    (𝔼 R, 𝔼 w, flag (missed s t x a b reuse i j R w)) ≤
    5121/2^53 + 𝔼 R, 𝔼 w, flag (exceptional s t x a b reuse i j R w hk) := by
  have h := Finset.expect_le_expect (s := Finset.univ) fun R _ =>
    Finset.expect_le_expect (s := Finset.univ) fun w _ => split s t x a b reuse i j R w hk hx
  simp only [Finset.expect_add_distrib] at h
  have ha := Finset.expect_le Finset.univ_nonempty fun R _ => signed (withRing s R) t (raw x) a b reuse
  exact h.trans (add_le_add_left ((add_le_add ha (gadget s t (raw x) a b reuse hk)).trans (by norm_num)) _)

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
