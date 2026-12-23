import FormalProof4FHE.LWE.GSWOneCircularCarry

/-! # Additive rigidity of simultaneous affine product corrections

Fix the public output of a compiler. Two distinct successful secrets
determine a ternary difference which identifies that ordered pair. -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Sidon
open Product Carry GSWSelfKey

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Table (q n : ℕ) := Fin n → Fin n → Term q n

variable {n q : ℕ} [NeZero q]

def digit (x y : Bool) : Fin 3 := if x = y then 0 else if x then 1 else 2
def code (x y : Bits n) := fun i ↦ digit (x i) (y i)

def err (W : ℕ) (F : Table q n) (x : Bits n) (i j : Fin n) :=
  LatticeCrypto.centeredRepr (value (binaryEmbed x) (F i j) +
    (W : ZMod q) * binaryEmbed x i * binaryEmbed x j)

def Good (W T : ℕ) (F : Table q n) (x : Bits n) :=
  ∀ i j, i ≠ j → (err W F x i j).natAbs ≤ T

variable {x y z w : Bits n} {W T : ℕ} {F : Table q n}

theorem diff (h : code x y = code z w) (i : Fin n) :
    bit x i - bit y i = bit z i - bit w i := by
  have ht : ∀ a b c d : Bool, digit a b = digit c d →
      (if a then (1:ℤ) else 0) - (if b then 1 else 0) =
      (if c then 1 else 0) - (if d then 1 else 0) := by decide
  exact ht _ _ _ _ (congrFun h i)

omit [NeZero q] in
theorem affine (h : code x y = code z w) (f : Term q n) :
    value (binaryEmbed x) f - value (binaryEmbed y) f =
      value (binaryEmbed z) f - value (binaryEmbed w) f := by
  simp only [value, dotProduct, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrArg (fun a : ℤ ↦ (a : ZMod q)) (diff h i)
  simp only [Int.cast_sub, bit_cast] at hi
  rw [hi]

omit [NeZero q] in
theorem pair_diff (hq : 2*W ≤ q) (ht : 4*T < W)
    (hx : Good W T F x) (hy : Good W T F y) (hz : Good W T F z) (hw : Good W T F w)
    (h : code x y = code z w) (i j : Fin n) (hij : i ≠ j) (hi : x i ≠ y i) :
    x j = z j ∧ y j = w j := by
  let e := err W F x i j - err W F y i j - (err W F z i j - err W F w i j)
  have he : e.natAbs ≤ 4*T := by
    have := hx i j hij
    have := hy i j hij
    have := hz i j hij
    have := hw i j hij
    unfold e
    omega
  let d := bit x i * bit x j - bit y i * bit y j - (bit z i * bit z j - bit w i * bit w j)
  have hd : (q:ℤ) ∣ e - (W:ℤ)*d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [e,d,err,Int.cast_sub,Int.cast_mul,Int.cast_natCast,bit_cast,
      ← LatticeCrypto.centeredRepr_intCast]
    linear_combination affine h (F i j)
  have hi' := diff h i
  have hj' := diff h j
  have hb (a : Bits n) (l : Fin n) : bit a l = 0 ∨ bit a l = 1 := by
    cases ha : a l <;> simp [bit,ha]
  have hn : bit x i ≠ bit y i := by
    intro hxy
    apply hi
    cases a : x i <;> cases b : y i <;> simp [bit,a,b] at hxy ⊢
  have hh : d = 1 ∨ d = -1 ∨ (bit x j = bit z j ∧ bit y j = bit w j) := by
    unfold d
    rcases hb x i with a|a <;> rcases hb y i with b|b <;>
      rcases hb z i with c|c <;> rcases hb w i with f|f <;>
      simp only [a,b,c,f,zero_mul,one_mul] <;>
      have := hb x j <;> have := hb z j <;> omega
  have hne : d ≠ 1 ∧ d ≠ -1 := by
    constructor <;> intro ha <;> rw [ha] at hd <;>
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega) <;> omega
  obtain ⟨h1,h2⟩ := (hh.resolve_left hne.1).resolve_left hne.2
  have inj (a b : Bits n) (ha : bit a j = bit b j) : a j = b j := by
    cases a' : a j <;> cases b' : b j <;> simp [bit,a',b'] at ha ⊢
  exact ⟨inj x z h1, inj y w h2⟩

end FormalProof4FHE.LWE.GSWOneCircular.Sidon
