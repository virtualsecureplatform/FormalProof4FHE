module
public import FormalProof4FHE.TFHE.PBSHistoryStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

/-- Number of selectable mask rows in the stock switching key. -/
def capacity := switched stock * (stock.ksRows * halfStep stock.ksBits)
theorem stock_capacity : capacity = 5516 := by decide +kernel

def adjust (d e : Direction) (u : Z) : Direction := fun i r j => d i r j + u * e i r j

theorem linear (c : Cipher) (d e : Direction) (u : Z) :
    coeff c (adjust d e u) = coeff c d + u * coeff c e := by
  unfold coeff
  rw [mul_neg,← neg_add,Finset.mul_sum,← Finset.sum_add_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  unfold adjust
  split <;> ring

def response (cs : List Cipher) (d : Direction) : Fin cs.length → Z :=
  fun i => coeff (cs.get i) d

def independent : List Cipher → Prop
  | [] => True
  | c::cs => Free ⟨cs,c⟩ ∧ independent cs

theorem onto (cs : List Cipher) (h : independent cs) : Function.Surjective (response cs) := by
  induction cs with
  | nil =>
    intro v
    exact ⟨0,funext fun i => Fin.elim0 i⟩
  | cons c cs ih =>
    intro v
    obtain ⟨⟨e,he,hu⟩,hs⟩ := h
    obtain ⟨d,hd⟩ := ih hs (Fin.tail v)
    change coeff c e = 1 at hu
    refine ⟨adjust d e (v 0 - coeff c d),?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change coeff c _ = v 0
      rw [linear,hu]
      ring
    change coeff (cs.get j) _ = v j.succ
    rw [linear,he (cs.get j) (List.get_mem cs j),mul_zero,add_zero]
    exact congrFun hd j

theorem limit (cs : List Cipher) (h : independent cs) : cs.length ≤ capacity := by
  have hc := Fintype.card_le_of_surjective _ (onto cs h)
  simp only [Direction,Suffix,Z,Fintype.card_fun,Fintype.card_fin,← pow_mul] at hc
  have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < 65536)).mp hc
  unfold capacity
  exact hn.trans_eq (by ring)

/-- The right input aliases the left input at every gate. -/
def loop (c : Cipher) : ℕ → Tree
  | 0 => .leaf c
  | n+1 => .gate (loop c n) (loop c n)

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (W : SwitchMasks) (c : Cipher)

def trace : ℕ → List Cipher
  | 0 => []
  | n+1 => query s t r (loop c n) (loop c n) W :: trace n

theorem length_trace (n : ℕ) : (trace s t r W c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,List.length_cons,ih]

theorem trace_mem (n : ℕ) (x : Cipher) (hx : x ∈ trace s t r W c n) :
    x ∈ past s t r W (loop c n) := by
  induction n with
  | zero => simp [trace] at hx
  | succ n ih =>
    rw [loop,past,List.mem_cons,List.mem_append]
    rw [trace,List.mem_cons] at hx
    exact hx.imp_right fun h => Or.inl (ih h)

/-- This obstructs extending the linear mask test to every link.
It makes no assertion that a ciphertext decrypts incorrectly. -/
theorem loop_limit (n : ℕ)
    (h : ∀ k < n, Free (record s t r (loop c k) (loop c k) W)) : n ≤ 5516 := by
  have hc : independent (trace s t r W c n) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      obtain ⟨d,hp,hd⟩ := h n (Nat.lt_succ_self _)
      rw [trace,independent]
      refine ⟨⟨d,?_,hd⟩,ih fun k hk => h k (Nat.lt_succ_of_lt hk)⟩
      intro x hx
      exact hp x (List.mem_append_left _ (trace_mem s t r W c n x hx))
  simpa only [length_trace,stock_capacity] using limit _ hc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
