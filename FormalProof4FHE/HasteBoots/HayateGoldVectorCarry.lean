module
public import FormalProof4FHE.HasteBoots.HayateGoldVectorProduct

@[expose] public section
/-! Three-word accumulation in mac_192_8x. The upper mask is the OR
of the two carry indications for the middle word. Its two bits cannot
both contribute at the same lane. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Simd

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

abbrev Triple := U × U × U

def amount (v : Triple) := v.1.val + 2^64*v.2.1.val + 2^128*v.2.2.val

def accumulate (w : Triple) (p : U × U) : Triple :=
  let u := plus w.1 p.1
  let t := plus w.2.1 p.2
  let v := maskAdd t (lt u w.1) t (word 1)
  let c := lt t w.2.1 || lt v t
  (u,v,maskAdd w.2.2 c w.2.2 (word 1))

def step (w : Triple) (a b : U) := accumulate w (product a b)

theorem mask_or (x a b c : U) :
    (maskAdd x (lt a b || lt c a) x (word 1)).val =
      if a.val < b.val ∨ c.val < a.val then (x.val + 1) % 2^64 else x.val := by
  rw [maskAdd_val]
  have one : (word 1).val = 1 := rfl
  by_cases h : a.val < b.val <;> by_cases k : c.val < a.val <;> simp [lt,h,k,one]

theorem carry_nats (x y z l h : ℕ) (hx : x < 2^64) (hy : y < 2^64) (hz : z < 2^64)
    (hl : l < 2^64) (hh : h < 2^64)
    (cap : x + 2^64*y + 2^128*z + (l + 2^64*h) < 2^192) :
    let u := (x+l) % 2^64
    let t := (y+h) % 2^64
    let v := if u < x then (t + 1) % 2^64 else t
    let c := if t < y ∨ v < t then (z + 1) % 2^64 else z
    u + 2^64*v + 2^128*c = x + 2^64*y + 2^128*z + (l + 2^64*h) := by
  dsimp only
  split_ifs <;> omega

theorem accumulate_exact (w : Triple) (p : U × U)
    (cap : amount w + (p.1.val + 2^64*p.2.val) < 2^192) :
    amount (accumulate w p) = amount w + (p.1.val + 2^64*p.2.val) := by
  let u := plus w.1 p.1
  let t := plus w.2.1 p.2
  let v := maskAdd t (lt u w.1) t (word 1)
  change u.val + 2^64*v.val +
    2^128*(maskAdd w.2.2 (lt t w.2.1 || lt v t) w.2.2 (word 1)).val = _
  have e : v.val = _ := maskAdd_lt t u w.1 t (word 1)
  have one : (word 1).val = 1 := rfl
  rewrite [mask_or,e,one]
  unfold u t
  rewrite [plus_val,plus_val]
  exact carry_nats _ _ _ _ _ w.1.isLt w.2.1.isLt w.2.2.isLt p.1.isLt p.2.isLt cap

theorem step_exact (w : Triple) (a b : U) (cap : amount w + a.val*b.val < 2^192) :
    amount (step w a b) = amount w + a.val*b.val := by
  rw [step,accumulate_exact,product_exact]
  rwa [product_exact]

end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Simd
