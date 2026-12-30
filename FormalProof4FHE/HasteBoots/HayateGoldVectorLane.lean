module
public import FormalProof4FHE.HasteBoots.HayateGoldWide

@[expose] public section
/-! Per-lane wrapping operations for the AVX-512 Goldilocks kernels.
Each mask decision uses the unsigned comparison on the wrapped result.
The two possible corrections agree with the native lazy u64 operations. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Simd

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 130000

abbrev U := GoldWord

def word (n : ℕ) : U := ⟨n % 2^64,Nat.mod_lt _ (by decide)⟩

def eps : U := word (2^32 - 1)
def base : U := word (2^32)
def modulus : U := word goldilocksModulus

def plus (a b : U) : U := word (a.val+b.val)
def minus (a b : U) : U := word (a.val+2^64-b.val)
def shr (a : U) : U := word (a.val >>> 32)
def shl (a : U) : U := word (a.val <<< 32)
def bitAnd (a b : U) : U := word (a.val &&& b.val)
def bitOr (a b : U) : U := word (a.val ||| b.val)
def mul32 (a b : U) : U := word (a.val % 2^32 * (b.val % 2^32))
def lt (a b : U) : Bool := decide (a.val < b.val)
def ge (a b : U) : Bool := decide (a.val ≥ b.val)
def maskAdd (x : U) (c : Bool) (a b : U) : U := if c then plus a b else x
def maskSub (x : U) (c : Bool) (a b : U) : U := if c then minus a b else x

def addition (a b : U) : U :=
  let s := plus a b
  let t := maskAdd s (lt s a) s eps
  maskAdd t (lt t s) t eps

def subtraction (a b : U) : U :=
  let s := minus a b
  let t := maskSub s (lt a b) s eps
  maskSub t (lt s t) t eps

def canon (a : U) : U := maskAdd a (ge a modulus) a eps

theorem eps_eq : eps.val = 4294967295 := rfl
theorem base_eq : base.val = 4294967296 := rfl
theorem modulus_eq : modulus.val = 18446744069414584321 := rfl

theorem plus_val (a b : U) : (plus a b).val = (a.val+b.val) % 2^64 := rfl
theorem minus_val (a b : U) : (minus a b).val = (a.val+2^64-b.val) % 2^64 := rfl

theorem carry (a b : U) : lt (plus a b) a = decide (2^64 ≤ a.val+b.val) := by
  have h := a.isLt
  have k := b.isLt
  unfold lt
  rw [plus_val]
  apply decide_eq_decide.mpr
  norm_num only [Nat.reducePow] at *
  omega

theorem maskAdd_val (x : U) (c : Bool) (a b : U) :
    (maskAdd x c a b).val = if c then (a.val+b.val) % 2^64 else x.val := by
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,maskAdd,plus_val]

theorem maskSub_val (x : U) (c : Bool) (a b : U) :
    (maskSub x c a b).val = if c then (a.val+2^64-b.val) % 2^64 else x.val := by
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,maskSub,minus_val]

theorem maskAdd_lt (x l r a b : U) :
    (maskAdd x (lt l r) a b).val =
      if l.val < r.val then (a.val+b.val) % 2^64 else x.val := by
  rw [maskAdd_val]
  by_cases h : l.val < r.val <;> simp [lt,h]

theorem maskSub_lt (x l r a b : U) :
    (maskSub x (lt l r) a b).val =
      if l.val < r.val then (a.val+2^64-b.val) % 2^64 else x.val := by
  rw [maskSub_val]
  by_cases h : l.val < r.val <;> simp [lt,h]

theorem add_nats (a b : ℕ) (ha : a < 2^64) (hb : b < 2^64) :
    let s := (a+b) % 2^64
    let t := if s < a then (s+4294967295) % 2^64 else s
    let u := s + if 2^64 ≤ a+b then 4294967295 else 0
    (if t < s then (t+4294967295) % 2^64 else t) =
      u % 2^64 + if 2^64 ≤ u then 4294967295 else 0 := by
  dsimp only
  split_ifs <;> omega

theorem sub_nats (a b : ℕ) (ha : a < 2^64) (hb : b < 2^64) :
    let s := (a+2^64-b) % 2^64
    let t := if a < b then (s+2^64-4294967295) % 2^64 else s
    let c := if a < b then 4294967295 else 0
    let u := (s+2^64-c) % 2^64
    (if s < t then (t+2^64-4294967295) % 2^64 else t) =
      if s < c then u-4294967295 else u := by
  dsimp only
  split_ifs <;> omega

theorem addition_eq (a b : U) : addition a b = add a b := by
  apply Fin.ext
  unfold addition
  dsimp only
  rw [maskAdd_lt,maskAdd_lt,plus_val,eps_eq]
  exact add_nats a.val b.val a.isLt b.isLt

theorem subtraction_eq (a b : U) : subtraction a b = sub a b := by
  let x := minus a b
  let y := maskSub x (lt a b) x eps
  refine Fin.ext ((maskSub_lt y x y y eps).trans ?_)
  have v : y.val = _ := maskSub_lt x a b x eps
  have u : x.val = _ := minus_val a b
  rewrite [v,u,eps_eq]
  exact sub_nats a.val b.val a.isLt b.isLt

theorem canon_val (a : U) : (canon a).val = goldCanonical a := by
  have h := a.isLt
  rw [canon,maskAdd_val,eps_eq,ge,modulus_eq,goldCanonical]
  unfold goldilocksModulus
  by_cases e : 18446744069414584321 ≤ a.val
  · rw [decide_eq_true (show a.val ≥ 18446744069414584321 from e),ite_eq_left rfl,ite_eq_left e]
    norm_num only [Nat.reducePow] at *
    omega
  · rw [decide_eq_false (show ¬ a.val ≥ 18446744069414584321 from e),ite_eq_right (by decide),ite_eq_right e]

theorem canon_value (a : U) : goldValue (canon a) = goldValue a := by
  rw [goldValue,canon_val]
  exact goldCanonical_cast a

end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Simd
