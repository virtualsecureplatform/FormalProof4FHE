import FormalProof4FHE.LWE.GSWOneCircularDigitMixHash

/-! # Two-universality of the upper digits over powers of two -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMix

open OracleComp
open scoped FormalProof4FHE ENNReal
open LeftoverHash (IsTwoUniversal)
open Recycle (Table rows batch encode pack)
open HelperEntropy (high)

/-! ## Retaining the upper digits of a word -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "P" => ZMod p
local notation "V" => ZMod v

def top (t v : ℕ) (x : P) : ZMod v := ((x.val / t : ℕ) : ZMod v)

theorem split (hp : p = t*v) (x : P) :
    ((x.val % t : ℕ) : P) + high hp (top t v x) = x := by
  have ht := (Nat.div_lt_iff_lt_mul (NeZero.pos t)).mpr
    (show x.val < v*t from x.val_lt.trans_eq (hp.trans (Nat.mul_comm _ _)))
  change _ + ((t * (top t v x).val : ℕ) : P) = x
  rw [top,ZMod.val_natCast,Nat.mod_eq_of_lt ht,← Nat.cast_add,Nat.mod_add_div,
    ZMod.natCast_zmod_val]

omit [NeZero p] in
theorem read (hp : p = t*v) (a : ℕ) (ha : a < t) (y : V) :
    top t v ((a:P) + high hp y) = y := by
  have hb : a + t*y.val < p := by
    rw [hp]
    exact (show a + t*y.val < t*(y.val+1) by rw [Nat.mul_succ]; omega).trans_le
      (Nat.mul_le_mul_left _ y.val_lt)
  change (((((a:P) + ((t*y.val:ℕ):P)).val / t : ℕ)) : V) = y
  rw [← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (NeZero.pos t),
    Nat.div_eq_of_lt ha,zero_add,ZMod.natCast_zmod_val]

theorem top_add (hp : p = t*v) (x : P) (y : V) :
    top t v (x + high hp y) = top t v x + y := by
  conv_lhs => rw [← split hp x,add_assoc,← map_add]
  exact read hp _ (Nat.mod_lt _ (NeZero.pos t)) _

omit [NeZero p] [NeZero t] in
theorem high_mul (hp : p = t*v) (x : V) : high hp x = (t:P) * (x.val:P) := by
  change ((t*x.val:ℕ):P) = _
  rw [Nat.cast_mul]

omit [NeZero t] [NeZero p] in
/-- Every positive coefficient difference below the discarded radix
can generate a shift by that radix in the original word. -/
theorem scaled {a b d : ℕ} (hp : p = 2^b) (ht : t = 2^a) (hd : 0 < d) (hu : d < t) :
    ∃ y : P, (d:P)*y = (t:P) := by
  have he : d.gcd p ∣ 2^b := hp ▸ Nat.gcd_dvd_right d p
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  have hl : i ≤ a := by
    have hf := (Nat.le_of_dvd hd (Nat.gcd_dvd_left d p)).trans hu.le
    rw [hi,ht] at hf
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hf
  have hv : d.gcd p ∣ t := by rw [hi,ht]; exact pow_dvd_pow 2 hl
  obtain ⟨j,hj⟩ := hv
  have hz : (d.gcd p : P) = (d:P) * (d.gcdA p:P) := by
    have h := congrArg (fun x : ℤ ↦ (x:P)) (Nat.gcd_eq_gcd_ab d p)
    simpa using h
  refine ⟨(d.gcdA p:P)*j,?_⟩
  rw [← mul_assoc,← hz,← Nat.cast_mul,← hj]

omit [NeZero t] [NeZero p] in
theorem difference {a b : ℕ} (hp : p = 2^b) (ht : t = 2^a) {x y : Fin t} (h : x ≠ y) :
    ∃ w : P, ((x.val:P) - (y.val:P))*w = (t:P) := by
  have hn : x.val ≠ y.val := fun he ↦ h (Fin.ext he)
  rcases lt_or_gt_of_ne hn with hxy|hyx
  · obtain ⟨z,hz⟩ := scaled hp ht (Nat.sub_pos_of_lt hxy)
      ((Nat.sub_le y.val x.val).trans_lt y.isLt)
    refine ⟨-z,?_⟩
    rw [← neg_sub (y.val:P),neg_mul_neg,← Nat.cast_sub hxy.le]
    exact hz
  obtain ⟨z,hz⟩ := scaled hp ht (Nat.sub_pos_of_lt hyx)
    ((Nat.sub_le x.val y.val).trans_lt x.isLt)
  exact ⟨z,by rw [← Nat.cast_sub hyx.le]; exact hz⟩

end

/-! ## Two-universality for the mask and the full column -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "P" => ZMod p
local notation "Vec" q:arg => Recycle.Vec q n

theorem shifts {a b : ℕ} (hp : p = t*v) (hp' : p = 2^b) (ht : t = 2^a) :
    Shifts t (top (p := p) t v) := by
  intro x y h z
  obtain ⟨w,hw⟩ := difference hp' ht h
  refine ⟨w*(z.val:P),fun r ↦ ?_⟩
  rw [nsmul_eq_mul,nsmul_eq_mul,← sub_mul,← mul_assoc,hw,← high_mul hp,top_add hp]

variable {A B C D I : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D]

omit [NeZero t] in
theorem Shifts.pi {f : A → B} (h : Shifts t f) :
    Shifts t (fun a : I → A ↦ fun i ↦ f (a i)) := by
  intro x y hh z
  choose u hu using fun i ↦ h x y hh (z i)
  exact ⟨u,fun v ↦ funext fun i ↦ hu i (v i)⟩

omit [NeZero t] in
theorem Shifts.prod {f : A → B} {g : C → D} (h : Shifts t f) (hg : Shifts t g) :
    Shifts t (Prod.map f g) := by
  intro x y hh z
  obtain ⟨u,hu⟩ := h x y hh z.1
  obtain ⟨v,hv⟩ := hg x y hh z.2
  exact ⟨(u,v),fun r ↦ Prod.ext (hu r.1) (hv r.2)⟩

def mask (t v : ℕ) (A : Vec p) : Recycle.Vec v n := fun i ↦ top t v (A i)

def column (t v : ℕ) : Recycle.Col p n → Recycle.Col v n := Prod.map (mask t v) (top t v)

theorem mask_shifts {a b : ℕ} (hp : p = t*v) (hp' : p = 2^b) (ht : t = 2^a) :
    Shifts t (mask (n := n) (p := p) t v) :=
  (shifts hp hp' ht).pi

theorem column_shifts {a b : ℕ} (hp : p = t*v) (hp' : p = 2^b) (ht : t = 2^a) :
    Shifts t (column (n := n) (p := p) t v) :=
  (mask_shifts hp hp' ht).prod (shifts hp hp' ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitMix
