module
public import FormalProof4FHE.TFHE.PBSExpansionSuffix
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

variable {α : Type} (N : α → α → α) (f : ℕ → α)

def value : Term n → α
  | wireIn i => f i
  | nandNode a b => N (value a) (value b)

theorem made (hc : ∀ x y, N x y = N y x) :
    value N f (make x y) = N (value N f x) (value N f y) := by
  rcases either x y with h|h
  · rw [h,value]
  rw [h,value,hc]

theorem evaluated (n : ℕ) (hc : ∀ x y, N x y = N y x)
    (hf : ∀ j, f (j%(n+1)) = f j) (os : List Op) (i : ℕ) :
    value N f (expr n os i) = Cone.eval N f os i := by
  induction os generalizing i with
  | nil => exact hf i
  | cons o ps ih =>
    cases i with
    | zero =>
      change value N f (make (expr n ps o.1) (expr n ps o.2)) =
        N (Cone.eval N f ps o.1) (Cone.eval N f ps o.2)
      rw [made _ _ _ _ hc,ih,ih]
    | succ i => exact ih i

theorem step_value (hx : 0 < depth x) :
    value N f x = N (value N f (left x)) (value N f (right x)) := by
  cases x with
  | wireIn => contradiction
  | nandNode => rfl

theorem correct (h : Ready t l) (hx : known l x) :
    Program.evaluate (n+1) N f (edges l) (address l x) = value N f x := by
  induction l generalizing x with
  | nil =>
    simp only [known,List.not_mem_nil,or_false] at hx
    cases x with
    | wireIn => rfl
    | nandNode => contradiction
  | cons u l ih =>
    rw [separate t u l h,Program.evaluate,lengths,address]
    have ht := tail t u l h
    by_cases he : x = u
    · subst x
      have hi := internal t u (h.member u List.mem_cons_self)
      simp only [ite_true,op]
      rw [ih _ ht (inputs t u _ l h (.inl rfl)),ih _ ht (inputs t u _ l h (.inr rfl))]
      exact (step_value u N f hi).symm
    simp only [he,(bound x l).ne,↓reduceIte]
    exact ih x ht (shrink u x l hx he)

def code (t : Term n) := Program.lower (n+1) (edges (schedule t))
def slot (t : Term n) := Program.index (n+1) (schedule t).length (address (schedule t) t)

theorem self : known (schedule t) t := by
  cases t with
  | wireIn => exact .inl rfl
  | nandNode => exact .inr ((listed _ _).mpr List.mem_cons_self)

theorem exact_eval : Cone.eval N f (code t) (slot t) = value N f t := by
  have hl := Program.correct (n+1) N f _ (legal t _ (ready t)) (address (schedule t) t)
    (by rw [lengths]; exact bound _ _)
  rw [lengths] at hl
  exact hl.trans (correct t t _ N f (ready t) (self t))

theorem code_length : (code t).length = (pool t).card := by
  rw [code,Program.length_lower,lengths,length]

theorem slot_lt (ht : 0 < depth t) : slot t < (code t).length := by
  have h := (self t).resolve_left ht.ne'
  have ht' := generated t _ h
  have hn := bound t (schedule t)
  rw [slot,Program.index,ite_eq_right (not_lt.mpr ht'),code,Program.length_lower,lengths]
  omega
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
