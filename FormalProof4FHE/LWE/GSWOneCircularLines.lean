import FormalProof4FHE.LWE.GSWOneCircularBodyCoverFamily
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod

/-! # Blocks with no repeated secret pairs

The block labels are affine functions on a prime field. Only the first
m abscissae are used, so the grid occupies m p secret coordinates. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Lines
open Interaction Internal Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {m p n : ℕ} [Fact p.Prime] (hm : m ≤ p) (hn : m*p ≤ n)

def label (i : Fin (p^2)) : Fin p × Fin p :=
  finProdFinEquiv.symm (Fin.cast (sq p) i)

def value (i : Fin (p^2)) (x : Fin m) : ZMod p :=
  ((label i).1.val : ZMod p) * x.val + (label i).2.val

def point (i : Fin (p^2)) (x : Fin m) : Fin n :=
  Fin.castLE hn (finProdFinEquiv (x, ⟨(value i x).val, (value i x).val_lt⟩))

def line (i : Fin (p^2)) := Finset.univ.image (point hn i)

theorem point_eq {i j : Fin (p^2)} {x y : Fin m}
    (h : point hn i x = point hn j y) : x = y ∧ value i x = value j y := by
  have he := finProdFinEquiv.injective (Fin.castLE_injective hn h)
  exact ⟨congrArg Prod.fst he, ZMod.val_injective p (congrArg (fun z ↦ z.2.val) he)⟩

theorem size (i : Fin (p^2)) : (line hn i).card = m := by
  rw [line, Finset.card_image_of_injective _ (fun _ _ h ↦ (point_eq hn h).1)]
  simp

def blocks : Blocks n (p^2) m where
  part := line hn
  size i := (size hn i).ge

private theorem cast_inj {x y : Fin m} (h : (x.val : ZMod p) = y.val)
    (hmp : m ≤ p) : x = y := by
  apply Fin.ext
  have he := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (x.isLt.trans_le hmp),
    ZMod.val_natCast_of_lt (y.isLt.trans_le hmp)] at he

include hm in
theorem same_line {i j : Fin (p^2)} {x y : Fin m} (hne : x ≠ y)
    (hx : value i x = value j x) (hy : value i y = value j y) : i = j := by
  have hd : (x.val : ZMod p) - y.val ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (cast_inj h hm)
  unfold value at hx hy
  have ha : ((label i).1.val : ZMod p) = (label j).1.val := by
    apply mul_right_cancel₀ hd
    rw [mul_sub, mul_sub]
    linear_combination hx - hy
  rw [ha] at hx
  have hb := add_left_cancel hx
  have he : label i = label j := Prod.ext (cast_inj ha le_rfl) (cast_inj hb le_rfl)
  have hi : Fin.cast (sq p) i = Fin.cast (sq p) j := finProdFinEquiv.symm.injective he
  exact Fin.ext (congrArg (fun z : Fin (p*p) ↦ z.val) hi)

include hm in
theorem unique {u v : Fin n} (huv : u ≠ v) {i j : Fin (p^2)}
    (hui : u ∈ line hn i) (hvi : v ∈ line hn i) (huj : u ∈ line hn j) (hvj : v ∈ line hn j) :
    i = j := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hui
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hvi
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp huj
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hvj
  obtain ⟨rfl,hx⟩ := point_eq hn hw
  obtain ⟨rfl,hy⟩ := point_eq hn hz
  exact same_line hm (fun h ↦ huv (congrArg (point hn i) h)) hx.symm hy.symm

include hm in
theorem touches_le (A : Groups (n.choose 2)) :
    (touches (blocks hn) A).card ≤ A.card := by
  have he (i : ↥(touches (blocks hn) A)) :
      ∃ c ∈ A, withinBlock (line hn i.val) c := (Finset.mem_filter.mp i.property).2
  choose f hf hw using he
  rw [← Fintype.card_coe, ← Fintype.card_coe A]
  refine Fintype.card_le_of_injective (fun i ↦ (⟨f i, hf i⟩ : ↥A)) ?_
  intro i j hij
  have hc : f i = f j := congrArg Subtype.val hij
  have hi := hw i
  rw [hc] at hi
  have hne : (Half.pair (f j)).1 ≠ (Half.pair (f j)).2 := by
    obtain ⟨x,y,hxy,heq⟩ := Triangle.covers (f j)
    rw [← heq, Half.pair_rank]
    exact hxy.ne
  exact Subtype.ext (unique hm hn hne hi.1 hi.2 (hw j).1 (hw j).2)

def width (k : ℕ) := Nat.sqrt (scale k ^ 5)

theorem positive (k : ℕ) : 0 < width k := Nat.sqrt_pos.mpr (pow_pos (scale_pos k) _)

def prime (k : ℕ) := Nat.find (Nat.exists_prime_lt_and_le_two_mul _ (positive k).ne')

theorem spec (k : ℕ) :
    Nat.Prime (prime k) ∧ width k < prime k ∧ prime k ≤ 2 * width k :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul _ (positive k).ne')

instance (k : ℕ) : Fact (prime k).Prime := ⟨(spec k).1⟩

theorem fits (k : ℕ) : width k * prime k ≤ dimension k := by
  have h : dimension k = 2 * scale k ^ 5 := by
    rw [← Interaction.size k]
    unfold sourceDimension
    ring
  rw [h]
  refine (Nat.mul_le_mul_left _ (spec k).2.2).trans ?_
  rw [mul_left_comm, ← sq]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

end FormalProof4FHE.LWE.GSWOneCircular.Lines
