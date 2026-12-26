module
public import FormalProof4FHE.TFHE.PBSStrideRenew
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant

open Circuit
variable (s : Setup stock) (t : Twiddles) (w : Sample) (p : ℕ → Bool) (f : ℕ → Cipher)

theorem of_free (q : Record) (h : Free q) : Shiftable q := by
  obtain ⟨d,hp,hc⟩ := h
  refine ⟨History.adjust 0 d 4,fun c hh => ?_,?_⟩
  · rw [linear,hp c hh,show coeff c 0 = 0 by simp [coeff]]
    ring
  rw [linear,hc,show coeff q.current 0 = 0 by simp [coeff]]
  ring

theorem earlier48 {d e : ℕ} (h : ¬ Aggregate.failure48 s t p f (chain e) w) (hle : d ≤ e) :
    ¬ Aggregate.failure48 s t p f (chain d) w := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    rw [chain_step] at h
    exact ih (fun ⟨i,hi⟩ => h ⟨i+1,hi⟩)

/-- A safe prefix and a return to a previous labeled rotation code certify
every later register, with the original key and no distributional premise. -/
theorem forever48 {d e : ℕ} (hlt : d < e)
    (hs : ¬ Aggregate.failure48 s t p f (chain e) w)
    (hr : tag s t w p f d = tag s t w p f e) (m : ℕ) :
    ¬ Aggregate.failure48 s t p f (chain m) w := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ e
    · exact earlier48 s t w p f hs hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show e+1 ≤ m by omega)
    have ht := recur s t w p f hr k
    rintro ⟨i,hi⟩
    cases i with
    | zero =>
      have ho : Aggregate.good s t p f (chain (d+1+k)) w 0 := by
        by_contra hn
        exact ih (d+1+k) (by omega) ⟨0,hn⟩
      apply hi
      change Aggregate.close s 48 (top s t w p f (e+1+k)).2 (top s t w p f (e+1+k)).1
      rw [← ht]
      exact ho
    | succ i =>
      rw [show e+1+k = e+k+1 by omega,chain_step] at hi
      exact ih (e+k) (by omega) ⟨i,hi⟩

/-- A first error rules out all returns up to and including the failing gate. -/
theorem distinct48 {m : ℕ} (hp : ¬ Aggregate.failure48 s t p f (chain m) w)
    (hf : Aggregate.fault s t p f (chain m) (0,0) w) :
    Set.InjOn (tag s t w p f) (Set.Iic m) := by
  have h : ∀ a b, a < b → b ≤ m → tag s t w p f a ≠ tag s t w p f b := by
    intro a b hab hb he
    have hn := forever48 s t w p f hab (earlier48 s t w p f hp hb) he (m+1)
    rw [chain_step] at hn
    exact hn ⟨0,hf.2.2⟩
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt fun hn => h b a hn ha he.symm)
    (le_of_not_gt fun hn => h a b hn hb he)


def passes (d : ℕ) :=
  tested s t w.1 w.2.2 (tree f (chain d) 0) (logic p (chain d) 0) w.2.1

def nextPaid (d : ℕ) :=
  paid s t (tree f (chain d) 0) (logic p (chain d) 0) w

def unpaid (d : ℕ) :=
  ¬ Aggregate.failure48 s t p f (chain d) w ∧
    Aggregate.fault s t p f (chain d) (0,0) w ∧ ¬ passes s t w p f d ∧
    Set.InjOn (tag s t w p f) (Set.Iic d)

theorem step_split (d : ℕ)
    (hp : ¬ Aggregate.failure48 s t p f (chain d) w)
    (hf : Aggregate.failure48 s t p f (chain (d+1)) w) :
    nextPaid s t w p f d ∨ unpaid s t w p f d := by
  rw [chain_step] at hf
  have hi : Aggregate.good s t p f (chain d) w 0 := by
    by_contra hn
    exact hp ⟨0,hn⟩
  have hn : ¬ Aggregate.good s t p f ((0,0)::chain d) w 0 := by
    obtain ⟨i,h⟩ := hf
    cases i with
    | zero => exact h
    | succ i => exact False.elim (hp ⟨i,h⟩)
  have ho := Aggregate.weaken s hi
  have he : Aggregate.fault s t p f (chain d) (0,0) w := ⟨ho,ho,hn⟩
  by_cases ht : passes s t w p f d
  · refine Or.inl ⟨?_,ht⟩
    unfold Aggregate.good at hi hn
    rw [eval_tree] at hi hn
    exact ⟨hi,hn⟩
  exact Or.inr ⟨hp,he,ht,distinct48 s t w p f hp he⟩

theorem split (d : ℕ) (h : Aggregate.failure48 s t p f (chain (d+4)) w) :
    Aggregate.failure48 s t p f (chain 4) w ∨
      ∃ j < d, nextPaid s t w p f (j+4) ∨ unpaid s t w p f (j+4) := by
  induction d with
  | zero => exact Or.inl h
  | succ d ih =>
    by_cases ht : Aggregate.failure48 s t p f (chain (d+4)) w
    · rcases ih ht with hh|⟨j,hj,h⟩
      · exact Or.inl hh
      exact Or.inr ⟨j,by omega,h⟩
    exact Or.inr ⟨d,by omega,step_split s t w p f (d+4) ht h⟩

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
