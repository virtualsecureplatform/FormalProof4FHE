import FormalProof4FHE.LWE.GSWOneCircularNativePrivateSecurity

/-! # Radix packing and the contribution of lower digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
open Prediction

section

variable {m q : ℕ} [NeZero q]
local notation "X" => ZMod q
local notation "Z" => ZMod (q^m)
local notation "Words" => Fin m → ZMod q

def number (x : Words) : ℕ := ∑ i, q^i.val * (x i).val
def pack (x : Words) : Z := ↑(number x)
def unpack (z : Z) : Words := fun i ↦ ((z.val / q^i.val : ℕ) : X)

omit [NeZero q] in
theorem number_succ (x : Fin (m+1) → X) :
    number x = (x 0).val + q * number (x ∘ Fin.succ) := by
  simp only [number,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',Finset.mul_sum,Function.comp_apply,mul_assoc]

theorem number_word (x : Words) (i : Fin m) :
    (number x / q^i.val : ℕ) % q = (x i).val := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [number_succ]
    cases i using Fin.cases with
    | zero => simp [Nat.mod_eq_of_lt (x 0).val_lt]
    | succ i =>
      rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (NeZero.pos _),Nat.div_eq_of_lt (x 0).val_lt,zero_add]
      exact ih _ _

omit [NeZero q] in
theorem word_natCast (v : ℕ) (i : Fin m) :
    unpack (v : Z) i = ((v / q^i.val : ℕ) : X) := by
  unfold unpack
  rw [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  have hd : q^i.val*q ∣ q^m := by
    rw [← pow_succ]
    exact pow_dvd_pow q i.isLt
  change (v % q^m / q^i.val) % q = (v / q^i.val) % q
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

theorem unpack_pack (x : Words) : unpack (pack x) = x := by
  funext i
  rw [pack,word_natCast,← ZMod.natCast_mod _ q,number_word,ZMod.natCast_zmod_val]

theorem bijective : Function.Bijective (pack (m := m) (q := q)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨Function.LeftInverse.injective unpack_pack,by simp [ZMod.card]⟩

theorem pack_unpack (z : Z) : pack (unpack z) = z := by
  obtain ⟨x,rfl⟩ := bijective.surjective z
  rw [unpack_pack]

def codec : (Words) ≃ Z :=
  ⟨pack,unpack,unpack_pack,pack_unpack⟩

theorem lower (x y : Words) (i : Fin m) (h : ∀ j < i, x j = y j) :
    number x % q^i.val = number y % q^i.val := by
  change number x ≡ number y [MOD q^i.val]
  rw [← ZMod.natCast_eq_natCast_iff,number,number,Nat.cast_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < i
  · rw [h j hj]
  have hz : (q:ZMod (q^i.val))^j.val = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ (le_of_not_gt hj))
  simp [hz]

theorem bit {w : ℕ} (hq : q = 2^w) (z : Z) (i : Fin m) (l : Fin w) :
    (unpack z i).val.testBit l.val = z.val.testBit (l.val + w*i.val) := by
  subst q
  simp [unpack,ZMod.val_natCast,Nat.testBit_mod_two_pow,l.isLt,← pow_mul,Nat.testBit_div_two_pow]

end

/-! ## Carries in a sum of packed words depend only on lower positions -/

section

variable {m q : ℕ} [NeZero q]
local notation "X" => ZMod q
local notation "Words" => Fin m → ZMod q

variable {α : Type} [Fintype α]
local notation "Items" => α → (Fin m → ZMod q)

def carry (f : Items) (e : Words) (i : Fin m) : ℕ :=
  ((∑ t, number (f t) % q^i.val) + number e % q^i.val) / q^i.val

theorem carry_le (f : Items) (e : Words) (i : Fin m) :
    carry f e i ≤ Fintype.card α := by
  have hp : 0 < q^i.val := pow_pos (NeZero.pos _) _
  apply Nat.le_of_lt_succ
  rw [carry,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  apply Nat.add_lt_add_of_le_of_lt _ (Nat.mod_lt _ hp)
  exact le_trans (Finset.sum_le_sum (fun _ _ ↦ (Nat.mod_lt _ hp).le))
    (by simp)

theorem lower_update (f : Items) (e : Words) (j i : Fin m) (v : X) (hi : i ≤ j) :
    carry f (Function.update e j v) i = carry f e i := by
  unfold carry
  rw [lower _ e i (fun l hl ↦ Function.update_of_ne (hl.trans_le hi).ne _ _)]

theorem quotient (f : Items) (e : Words) (i : Fin m) :
    ((∑ t, number (f t)) + number e) / q^i.val =
      carry f e i + ((∑ t, number (f t) / q^i.val) + number e / q^i.val) := by
  let d := q^i.val
  have he : (∑ t, number (f t) % d) + number e % d +
      d * ((∑ t, number (f t) / d) + number e / d) =
      (∑ t, number (f t)) + number e := by
    rw [mul_add,add_add_add_comm,Finset.mul_sum,← Finset.sum_add_distrib]
    simp only [Nat.mod_add_div]
  conv_lhs => rw [← he,Nat.add_mul_div_left _ _ (by unfold d; exact pow_pos (NeZero.pos _) _)]
  rfl

theorem unpack_sum (f : Items) (e : Words) (i : Fin m) :
    unpack ((∑ t, pack (f t)) + pack e) i =
      (∑ t, f t i) + (carry f e i:X) + e i := by
  have hw (x : Words) : ((number x / q^i.val:ℕ) : X) = x i := by
    rw [← ZMod.natCast_mod _ q,number_word,ZMod.natCast_zmod_val]
  simp only [pack,← Nat.cast_sum,← Nat.cast_add,word_natCast,quotient]
  simp only [Nat.cast_add,Nat.cast_sum,hw]
  abel

def stage (f : Items) (j : ℕ) (e : Words) : Words :=
  fun i ↦ (∑ t, f t i) + (if i.val < j then (carry f e i:X) else 0) + e i

omit [NeZero q] in
theorem start (f : Items) (e : Words) :
    stage f 0 e = (∑ t, f t) + e := by
  funext i
  simp [stage,Finset.sum_apply]

theorem finish (f : Items) (e : Words) :
    stage f m e = unpack ((∑ t, pack (f t)) + pack e) := by
  funext i
  rw [unpack_sum]
  simp only [stage,ite_eq_left i.isLt]

theorem update (f : Items) (e : Words) (j : Fin m) (v : X) :
    stage f (j.val+1) (Function.update e j v) =
      stage f j.val (Function.update e j ((carry f e j:X)+v)) := by
  funext i
  unfold stage
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [ite_eq_left (show i.val < j.val from h),
      ite_eq_left (show i.val < j.val+1 from Nat.lt_succ_of_lt h),lower_update f e j i _ h.le,
      Function.update_of_ne h.ne]
  · simp [lower_update f e i i _ le_rfl,add_assoc]
  simp only [ite_eq_right (show ¬i.val < j.val+1 from not_lt_of_ge h),
    ite_eq_right (show ¬i.val < j.val from not_lt_of_ge h.le),Function.update_of_ne h.ne']

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
