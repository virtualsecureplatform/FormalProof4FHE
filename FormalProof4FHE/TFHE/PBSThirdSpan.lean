module
public import FormalProof4FHE.TFHE.PBSThird
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

/-- Reduce the map on switching-mask translations modulo two. -/
def red : Z →+* ZMod 2 := ZMod.castHom (show 2 ∣ 65536 by decide) _

theorem red_unit (x : ZMod 65536) (h : red x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (show 0 < 16 by decide)).mpr
  intro hx
  apply h
  change ZMod.castHom (show 2 ∣ 65536 by decide) (ZMod 2) x = 0
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
  exact hx

def bitRow (c : Cipher) (d : Direction) : ZMod 2 := red (coeff c d)

theorem bit_adjust (c : Cipher) (d e : Direction) (b : Z) :
    bitRow c (History.adjust d e b) = bitRow c d + red b * bitRow c e := by
  rw [bitRow,linear,map_add,map_mul]; rfl

theorem free_of_odd (cs : List Cipher) (c : Cipher) (d : Direction)
    (hp : ∀ a ∈ cs, coeff a d = 0) (ho : bitRow c d ≠ 0) :
    Free ⟨cs,c⟩ := by
  have hx : IsUnit (coeff c d) := red_unit _ ho
  obtain ⟨u,hu⟩ := hx.exists_left_inv
  refine ⟨History.adjust 0 d u,?_,?_⟩
  · intro a ha
    rw [linear,hp a ha,mul_zero,add_zero]
    simp [coeff]
  change coeff c _ = 1
  rw [linear,show coeff c 0 = 0 by simp [coeff],zero_add]
  exact hu

theorem dual_pair (x y : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩) :
    ∃ u v, coeff x u = 1 ∧ coeff y u = 0 ∧ coeff x v = 0 ∧ coeff y v = 1 := by
  obtain ⟨d,_,hd⟩ := available x hx
  obtain ⟨v,hv,he⟩ := hy
  change coeff x d = 1 at hd
  change coeff y v = 1 at he
  have hz : coeff x v = 0 := hv _ List.mem_cons_self
  exact ⟨History.adjust d v (-coeff y d),v,by rw [linear,hz,hd]; ring,
    by rw [linear,he]; ring,hz,he⟩

/-- Failure to extend the two translations forces a binary relation on
all signed switch slots, including the slots for magnitude two. -/
theorem dependence (x y z : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩)
    (hz : ¬ Free ⟨[x,y],z⟩) :
    ∃ a b : ZMod 2, ∀ d, bitRow z d = a * bitRow x d + b * bitRow y d := by
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_pair x y hx hy
  refine ⟨bitRow z u,bitRow z v,fun d => ?_⟩
  let e := History.adjust (History.adjust d u (-coeff x d)) v (-coeff y d)
  have he : ∀ c ∈ [x,y], coeff c e = 0 := by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> simp only [e,linear,hxu,hyu,hxv,hyv] <;> ring
  have h : bitRow z e = 0 := not_not.mp (fun h => hz (free_of_odd _ _ e he h))
  unfold e at h
  rw [bit_adjust,bit_adjust,map_neg,map_neg] at h
  unfold bitRow at *
  linear_combination h

def lowSlot (i : Suffix) (r : Fin stock.ksRows) := singleRow i r ⟨0,by decide⟩ 1

theorem slot_bit (c : Cipher) (i : Suffix) (r : Fin stock.ksRows) :
    ((bitRow c (lowSlot i r)).val : ℤ) = Direct.digit i r c % 2 := by
  rw [bitRow,lowSlot,single_eq]
  have h : -2 ≤ Direct.digit i r c ∧ Direct.digit i r c < 2 := by
    unfold Direct.digit ksDigit signedDigit Tail.digit
    simp only [show stock.ksBits = 2 by rfl,show halfStep 2 = 2 by decide]
    omega
  generalize Direct.digit i r c = z at *
  obtain ⟨hl,hu⟩ := h
  interval_cases z <;> decide +kernel

def sameBits (x y : Cipher) :=
  ∀ i r, Direct.digit i r x % 2 = Direct.digit i r y % 2

def linked (x y z : Cipher) (b : ZMod 2) :=
  ∀ i, bitRow z (axis i 1) = bitRow x (axis i 1) + b * bitRow y (axis i 1)

theorem alternatives (x y z : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩)
    (hz : ¬ Free ⟨[x,y],z⟩) :
    ¬ active z ∨ sameBits y z ∨ ∃ b, linked x y z b := by
  obtain ⟨a,b,h⟩ := dependence x y z hx hy hz
  have split2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases split2 a with rfl|rfl
  · simp only [zero_mul,zero_add] at h
    rcases split2 b with rfl|rfl
    · left
      intro ha
      obtain ⟨d,_,hd⟩ := available z ha
      change coeff z d = 1 at hd
      have hh := h d
      simp only [bitRow,hd,map_one,zero_mul] at hh
      exact one_ne_zero hh
    right; left
    intro i r
    rw [← slot_bit,← slot_bit,h,one_mul]
  exact Or.inr (Or.inr ⟨b,fun i => (h _).trans (by rw [one_mul])⟩)

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
theorem linked_bound (y z : Cipher) (b : ZMod 2) :
    (𝔼 m, flag (linked (firstQuery k bits e m) y z b)) ≤ 1/2^80 := by
  apply perm_bound _ (fun u => Equiv.addRight (move u))
  intro m
  apply unique_average
  · intro u v hu hv
    funext j
    apply Fin.ext
    let i : Suffix := ⟨j.val,by change _ < 394;omega⟩
    have hh := add_right_cancel ((hu i).symm.trans (hv i))
    have he := congrArg (fun a : ZMod 2 => (a.val:ℤ)) hh
    change ((bitRow (firstQuery k bits e (m + move u)) (lowSlot i ⟨0,by decide⟩)).val:ℤ) =
      ((bitRow (firstQuery k bits e (m + move v)) (lowSlot i ⟨0,by decide⟩)).val:ℤ) at he
    rw [slot_bit,slot_bit] at he
    change parity (firstQuery k bits e (m + move u)) i =
      parity (firstQuery k bits e (m + move v)) i at he
    have h := (parity_move k bits e m u j).symm.trans (he.trans (parity_move k bits e m v j))
    have := (v j).isLt
    have := (u j).isLt
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
