module
public import FormalProof4FHE.HasteBoots.HayateBase
public import FormalProof4FHE.HasteBoots.RadixCanonicity

@[expose] public section
/-!
# The two canonical decompositions used by HayateBoots

The main lookup saves six borrow columns per ciphertext half.
The four low bytes share one flag. A linear combination of the high
bytes and that flag has to be nonzero. The key switch uses ordinary
five-bit limbs with the initial and final zero borrows omitted.
The comparison tables are interpreted in the challenge field.
-/
namespace FormalProof4FHE.HasteBoots.HayateRadix

open NativeFields (Goldilocks goldilocksModulus)
open HayateGoldSix (K)
open HayateBase (up)
open RadixCanonicity
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

abbrev F := Goldilocks
abbrev p := goldilocksModulus

def join {d : ℕ} (r : ℕ) (a : Fin d → F) : F :=
  ∑ i, (r : F)^i.val * a i

theorem canonical {d r : ℕ} (hr : 1 < r) (a : Fin d → F)
    (small : ∀ i, (a i).val < r)
    (bound : value r (fun i => (a i).val) < p) (i : Fin d) :
    a i = (((join r a).val / r^i.val % r : ℕ) : F) := by
  have eq : ((value r (fun i => (a i).val) : ℕ) : F) = join r a := by
    simp only [value,join,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt bound] at h
  rw [← h,← digits_eq_mod hr (fun j => (a j).val) small i,ZMod.natCast_zmod_val]

theorem nat_read {x : F} {a : ℕ} (small : a < p) (eq : up x = (a : K)) : x.val = a := by
  have h : x = (a : F) := up.injective (by rw [eq,map_natCast])
  exact (congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt small)

def low (x b : K) := (∃ i : Fin 256, x = (i.val : K) ∧ b = 0) ∨ (x = 0 ∧ b = 1)
def high (x : K) := ∃ i : Fin 256, x = (i.val : K)
def nonzero (x : K) := ∃ i : Fin 1021, x = ((i.val+1 : ℕ) : K)
def guard (a : Fin 8 → F) (b : K) : K :=
  1020 - up (a 4) - up (a 5) - up (a 6) - up (a 7) + b

structure ByteChecks (a : Fin 8 → F) (b : K) : Prop where
  lo : ∀ i : Fin 4, low (up (a ⟨i.val, by omega⟩)) b
  hi : ∀ i : Fin 4, high (up (a ⟨4+i.val, by omega⟩))
  last : nonzero (guard a b)

theorem ByteChecks.small {a : Fin 8 → F} {b : K} (h : ByteChecks a b) (i : Fin 8) :
    (a i).val < 256 := by
  have mem : high (up (a i)) := by
    by_cases idx : i.val < 4
    · rcases h.lo ⟨i.val,idx⟩ with ⟨k,eq,_⟩|⟨eq,_⟩
      · exact ⟨k,eq⟩
      exact ⟨0,eq.trans (by simp)⟩
    obtain ⟨j,hj⟩ : ∃ j : Fin 4, (⟨4+j.val,by omega⟩ : Fin 8) = i :=
      ⟨⟨i.val-4,by omega⟩,Fin.ext (by simp; omega)⟩
    rw [← hj]
    exact h.hi j
  obtain ⟨k,eq⟩ := mem
  exact (nat_read (k.isLt.trans (show 256 < p by decide)) eq).trans_lt k.isLt

theorem ByteChecks.top {a : Fin 8 → F} {b : K} (h : ByteChecks a b)
    (h4 : (a 4).val = 255) (h5 : (a 5).val = 255)
    (h6 : (a 6).val = 255) (h7 : (a 7).val = 255) (i : Fin 4) :
    (a ⟨i.val, by omega⟩).val = 0 := by
  have read (j : Fin 8) (eq : (a j).val = 255) : up (a j) = 255 := by
    rw [← ZMod.natCast_zmod_val (a j),map_natCast,eq]
    norm_num
  obtain ⟨k,eq⟩ := h.last
  simp only [guard,read 4 h4,read 5 h5,read 6 h6,read 7 h7] at eq
  norm_num at eq
  rcases h.lo i with ⟨_,_,hb⟩|⟨hz,_⟩
  · have same : up (0 : F) = ((k.val+1 : ℕ) : K) := by
      rw [map_zero,← hb]
      simpa using eq
    have v := nat_read (a := k.val+1) (lt_of_le_of_lt (show k.val+1 ≤ 1021 by omega)
      (show 1021 < p by decide)) same
    simp at v
  · exact nat_read (a := 0) (by decide) (by simpa using hz)

theorem byte_bound (a : Fin 8 → ℕ) (s : ∀ i, a i < 256)
    (top : a 4 = 255 → a 5 = 255 → a 6 = 255 → a 7 = 255 →
      a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) : value 256 a < p := by
  have s0 := s 0
  have s1 := s 1
  have s2 := s 2
  have s3 := s 3
  have s4 := s 4
  have s5 := s 5
  have s6 := s 6
  have s7 := s 7
  change value 256 a < 18446744069414584321
  rw [value_succ,value_succ,value_succ,value_succ,value_succ,value_succ,value_succ,value_succ]
  simp only [value,Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero]
  change a 0+256*(a 1+256*(a 2+256*(a 3+256*(a 4+256*(a 5+256*(a 6+256*a 7)))))) <
    18446744069414584321
  omega

theorem bytes {a : Fin 8 → F} {b : K} (h : ByteChecks a b) (i : Fin 8) :
    a i = (((join 256 a).val / 256^i.val % 256 : ℕ) : F) := by
  refine canonical (by decide) a h.small (byte_bound _ h.small ?_) i
  intro h4 h5 h6 h7
  have t := h.top h4 h5 h6 h7
  exact ⟨t 0,t 1,t 2,t 3⟩

def extend (b : Fin 12 → F) : Fin 14 → F :=
  Fin.cons (0 : F) (Fin.snoc b (0 : F))

theorem ends (b : Fin 12 → F) : extend b 0 = 0 ∧ extend b (Fin.last 13) = 0 := by
  constructor
  · simp [extend]
  · change extend b (Fin.last 12).succ = 0
    rw [extend,Fin.cons_succ,Fin.snoc_last]

def outgoing (i x y : ℕ) := if modulusDigit p 32 i < x+y then 1 else 0

def transition (i : ℕ) (x y z : K) :=
  ∃ (a : Fin 32) (b : Fin 2), x = (a.val : K) ∧ y = (b.val : K) ∧
    z = ((outgoing i a.val b.val : ℕ) : K)

def KeyChecks (a : Fin 13 → F) (b : Fin 12 → F) := ∀ i : Fin 13,
  transition i.val (up (a i)) (up (extend b i.castSucc)) (up (extend b i.succ))

theorem step {i : ℕ} {x y z : F} (h : transition i (up x) (up y) (up z)) :
    x.val < 32 ∧ x.val+y.val ≤ modulusDigit p 32 i + 32*z.val := by
  obtain ⟨a,b,ex,ey,ez⟩ := h
  have t : outgoing i a.val b.val < p := by unfold outgoing; split <;> decide
  rw [nat_read (a.isLt.trans (show 32 < p by decide)) ex,
    nat_read (b.isLt.trans (show 2 < p by decide)) ey,nat_read t ez]
  exact ⟨a.isLt,transition_bound a.isLt (by omega)⟩

theorem key {a : Fin 13 → F} {b : Fin 12 → F} (h : KeyChecks a b) (i : Fin 13) :
    a i = (((join 32 a).val / 32^i.val % 32 : ℕ) : F) := by
  have bound := weighted_bound 32 13 (fun j => (a j).val) (fun j => modulusDigit p 32 j.val)
    (fun j => (extend b j).val) (fun j => (step (h j)).2)
  rw [(ends b).1,(ends b).2,ZMod.val_zero,add_zero,mul_zero,add_zero,
    modulus_value p 32 13 (by decide)] at bound
  exact canonical (by decide) a (fun j => (step (h j)).1)
    (lt_of_le_of_lt bound (show p - 1 < p by decide)) i

end
end FormalProof4FHE.HasteBoots.HayateRadix
