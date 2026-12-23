module
public import FormalProof4FHE.TFHE.PBSExpansionTaper
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

variable (l : List (Term n))

theorem first (ht : 0 < depth t) : ∃ l, schedule t = t::l := by
  have hm := (self t).resolve_left ht.ne'
  cases hs : schedule t with
  | nil => rw [hs] at hm;contradiction
  | cons x l =>
    have hx : x ∈ nodes t := (listed t x).mp (by rw [hs];exact List.mem_cons_self)
    have hp := sorted t
    rw [hs] at hp
    have he : x = t := by
      rcases parent t x hx with h|⟨y,hy,h⟩
      · exact h
      have hi := earlier t x y hy h
      have hl := (listed t y).mpr hy
      rw [hs,List.mem_cons] at hl
      rcases hl with rfl|hl
      · exact False.elim ((lt_irrefl _) hi)
      exact False.elim (hi.not_ge ((List.pairwise_cons.mp hp).1 _ hl))
    exact ⟨l,by rw [he]⟩

def position (t x : Term n) := Program.index (n+1) (schedule t).length (address (schedule t) x)

theorem last (ht : 0 < depth t) : position t t = 0 := by
  obtain ⟨l,hs⟩ := first t ht
  rw [position,hs,List.length_cons,address,ite_eq_left rfl,Program.last]

theorem nonempty (ht : 0 < depth t) : 0 < (code t).length := by
  obtain ⟨l,hs⟩ := first t ht
  rw [code,Program.length_lower,lengths,hs,List.length_cons]
  omega

theorem slots (hd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    ∃ v ∈ l, Program.index (n+1) l.length (address l v) = i := by
  induction l generalizing i with
  | nil => contradiction
  | cons u l ih =>
    cases i with
    | zero =>
      exact ⟨u,List.mem_cons_self,by rw [List.length_cons,address,ite_eq_left rfl,Program.last]⟩
    | succ i =>
      obtain ⟨hu,hd⟩ := List.nodup_cons.mp hd
      obtain ⟨v,hv,he⟩ := ih hd _ (Nat.lt_of_succ_lt_succ hi)
      have hn : v ≠ u := fun h => hu (h ▸ hv)
      refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
      rw [List.length_cons,address,ite_eq_right hn,Program.next _ _ _ (bound v l),he]

theorem from_tail (ht : 0 < depth t) (i : ℕ) (hi : i+1 < (code t).length) :
    ∃ v ∈ schedule t, v ≠ t ∧ position t v = i+1 := by
  rw [code,Program.length_lower,lengths] at hi
  obtain ⟨v,hv,he⟩ := slots _ (distinct t) (i+1) hi
  refine ⟨v,hv,?_,he⟩
  intro h
  subst v
  exact Nat.succ_ne_zero _ (he.symm.trans (last t ht))

theorem lookup {α : Type} (N : α → α → α) (f : ℕ → α) (hx : x ∈ schedule t) :
    Cone.eval N f (code t) (position t x) = value N f x := by
  have hl := Program.correct (n+1) N f _ (legal t _ (ready t)) (address (schedule t) x)
    (by rw [lengths]; exact bound _ _)
  rw [lengths] at hl
  exact hl.trans (correct t x _ N f (ready t) (.inr hx))
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
