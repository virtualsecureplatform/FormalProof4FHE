module
public import FormalProof4FHE.HasteBoots.WhirStatementMiner
public import FormalProof4FHE.HasteBoots.RadixCanonicity
public import FormalProof4FHE.HasteBoots.CanonicalPBS

@[expose] public section
/-! Syntactic constraints on the final registered rows. Equality and
multiplication follow from row placement, independently of the memories. -/
namespace FormalProof4FHE.HasteBoots.WhirRadixRows
open WhirGoldFour (K)
open NativeFields (Goldilocks goldilocksModulus)
open WhirAuxBuilder
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open WhirPulled (lift)
noncomputable section

variable {n m k : ℕ} (c : Circuit n m k)

def sub (x y : Linear m) := add x (scale (-1) y)

def Equal (x y : Linear m) :=
  x.row = y.row ∨ ∃ j, c.equations j = (sub x y).row

def Product (x y z : Linear m) :=
  ∃ p : MulRow m, c.gates p.idx = gate p ∧ Equal c x (cell p.left) ∧
    Equal c y (cell p.right) ∧ Equal c z (output p)

def Bit (x : Linear m) :=
  Equal c x (constant 0) ∨ Equal c x (constant 1) ∨ Product c x x x

def Valid (a g : Memory) :=
  (∀ j, (c.equations j).value a g = 0) ∧ WhirGateCubic.Correct c a g

variable {c} {a g : Memory}

theorem read_sub (x y : Linear m) : value a g (sub x y) = value a g x - value a g y := by
  rw [sub,read_add,read_scale,neg_one_mul,sub_eq_add_neg]

theorem equal (ok : Valid c a g) {x y : Linear m} (h : Equal c x y) :
    value a g x = value a g y := by
  rcases h with e|⟨j,e⟩
  · unfold value
    rw [e]
  have z := ok.1 j
  rw [e] at z
  exact sub_eq_zero.mp ((read_sub x y).symm.trans z)

theorem product (ok : Valid c a g) {x y z : Linear m} (h : Product c x y z) :
    value a g x * value a g y = value a g z := by
  obtain ⟨p,atRow,hx,hy,hz⟩ := h
  rw [equal ok hx,equal ok hy,equal ok hz,read_cell,read_cell,read_output a g ok.2 p atRow]

theorem bit (ok : Valid c a g) {x : Linear m} (h : Bit c x) :
    ∃ b : ℕ, b < 2 ∧ value a g x = b := by
  rcases h with h|h|h
  · exact ⟨0,by decide,by rw [equal ok h,read_constant,Nat.cast_zero]⟩
  · exact ⟨1,by decide,by rw [equal ok h,read_constant,Nat.cast_one]⟩
  have e := product ok h
  have z : value a g x * (value a g x - 1) = 0 := by rw [mul_sub,mul_one,e,sub_self]
  rcases mul_eq_zero.mp z with zero|one
  · exact ⟨0,by decide,by rw [zero,Nat.cast_zero]⟩
  · exact ⟨1,by decide,by rw [sub_eq_zero.mp one,Nat.cast_one]⟩

abbrev Word (m : ℕ) := Fin 64 → Linear m

def slice (w : Word m) (off width : ℕ) : Linear m :=
  total fun j : Fin width => scale (2^j.val)
    (if h : off + j.val < 64 then w ⟨off+j.val,h⟩ else constant 0)

theorem packed {w : Word m} {digits : Fin 64 → ℕ}
    (small : ∀ i, digits i < 2) (read : ∀ i, value a g (w i) = digits i) (off width : ℕ) :
    value a g (slice w off width) =
      ((RadixCanonicity.value 2 digits / 2^off % 2^width : ℕ) : K) := by
  let x := RadixCanonicity.value 2 digits
  have atBit (j : Fin width) :
      value a g (if h : off + j.val < 64 then w ⟨off+j.val,h⟩ else constant 0) =
        (((x / 2^off) / 2^j.val % 2 : ℕ) : K) := by
    rw [Nat.div_div_eq_div_mul,← pow_add]
    split
    next h =>
      rw [read]
      exact congrArg Nat.cast (RadixCanonicity.digits_eq_mod (by decide) digits small ⟨_,h⟩)
    next h =>
      have lt : x < 2^(off + j.val) :=
        (RadixCanonicity.value_lt_pow (by decide) digits small).trans_le
          (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))
      rw [read_constant,Nat.div_eq_of_lt lt,Nat.zero_mod,Nat.cast_zero]
  have eq := RadixCanonicity.value_mod_digits 2 (x / 2^off) width
  have mod : x / 2^off % 2^width =
      RadixCanonicity.value 2 (fun j : Fin width => (x / 2^off) / 2^j.val % 2) :=
    Nat.add_right_cancel ((Nat.mod_add_div _ _).trans eq.symm)
  change _ = ((x / 2^off % 2^width : ℕ) : K)
  rw [mod,slice,read_total]
  simp only [read_scale,atBit,RadixCanonicity.value,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]

def Canonical (c : Circuit n m k) (w : Word m) :=
  (∀ i, Bit c (w i)) ∧ ∃ y,
    Product c (sub (constant ((4294967295 : ℕ) : K)) (slice w 32 32)) y (slice w 0 32)

theorem range {w : Word m} {digits : Fin 64 → ℕ} (ok : Valid c a g)
    (guarded : Canonical c w) (small : ∀ i, digits i < 2)
    (read : ∀ i, value a g (w i) = digits i) :
    RadixCanonicity.value 2 digits < goldilocksModulus := by
  let x := RadixCanonicity.value 2 digits
  have size : x < 2^64 := RadixCanonicity.value_lt_pow (by decide) digits small
  change x < 18446744069414584321
  by_cases high : x / 2^32 = 4294967295
  · obtain ⟨y,h⟩ := guarded.2
    have eq := product ok h
    rw [read_sub,read_constant,packed small read,packed small read] at eq
    change (((4294967295 : ℕ) : K) - ((x / 2^32 % 2^32 : ℕ) : K)) * value a g y =
      ((x / 2^0 % 2^32 : ℕ) : K) at eq
    rw [high,show (4294967295 : ℕ) % 2^32 = 4294967295 by decide,sub_self,
      zero_mul,pow_zero,Nat.div_one] at eq
    have base : ((x % 2^32 : ℕ) : Goldilocks) = 0 := by
      apply lift.injective
      rw [map_natCast,map_zero,eq]
    have z := congrArg ZMod.val base
    rw [ZMod.val_natCast_of_lt (by unfold goldilocksModulus; omega),ZMod.val_zero] at z
    omega
  · omega

inductive Source (m : ℕ) where
  | literal (x : Goldilocks)
  | hidden (w : Word m)

def Linked (c : Circuit n m k) (x : Linear m) : Source m → Prop
  | .literal y => Equal c x (constant (lift y))
  | .hidden w => Equal c x (slice w 0 64) ∧ Canonical c w

def digit (s : Source m) (bits j : ℕ) : Linear m :=
  match s with
  | .literal y => constant ((y.val / (2^bits)^j % 2^bits : ℕ) : K)
  | .hidden w => slice w (bits*j) bits

theorem read_digit (ok : Valid c a g) {x : Linear m} {s : Source m}
    (link : Linked c x s) {y : Goldilocks} (hx : value a g x = lift y) (bits j : ℕ) :
    value a g (digit s bits j) = lift ((y.val / (2^bits)^j % 2^bits : ℕ) : Goldilocks) := by
  cases s with
  | literal z =>
    have same : y = z := lift.injective (hx.symm.trans
      ((equal ok link).trans (read_constant _ _ _)))
    rw [same,digit,read_constant,map_natCast]
  | hidden w =>
    obtain ⟨row,guarded⟩ := link
    choose digits small read using fun i => bit ok (guarded.1 i)
    have bound := range ok guarded small read
    have eq := hx.symm.trans (equal ok row)
    rw [packed small read,pow_zero,Nat.div_one,
      Nat.mod_eq_of_lt (RadixCanonicity.value_lt_pow (by decide) digits small)] at eq
    have same : y = (RadixCanonicity.value 2 digits : Goldilocks) := by
      apply lift.injective
      rw [map_natCast,eq]
    rw [digit,packed small read,same,ZMod.val_natCast_of_lt bound,map_natCast,pow_mul]

end
end FormalProof4FHE.HasteBoots.WhirRadixRows
