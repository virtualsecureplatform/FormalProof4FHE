module
public import FormalProof4FHE.HasteBoots.HayateGoldVectorHalves

@[expose] public section
/-! Four unsigned 32-bit products and the carry comparison used in
mul_64x64_8x. The first intermediate cannot overflow. A carry from
the second contributes 2³² to the upper word. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Simd

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def product (a b : U) : U × U :=
  let p00 := mul32 a b
  let p01 := mul32 a (shr b)
  let p10 := mul32 (shr a) b
  let p11 := mul32 (shr a) (shr b)
  let mid0 := plus p01 (shr p00)
  let mid := plus mid0 p10
  let lo := bitOr (bitAnd p00 eps) (shl mid)
  let hi := plus p11 (shr mid)
  (lo,maskAdd hi (lt mid p10) hi base)

theorem product_nats (p q r s : ℕ) (hq : q ≤ 18446744065119617025) (hp : p < 2^64)
    (hr : r < 2^64) (hs : s ≤ 18446744065119617025)
    (cap : p + 2^32*(q+r)+2^64*s < 2^128) :
    let t := (q+p/2^32) % 2^64
    let m := (t+r) % 2^64
    let v := (s+m/2^32) % 2^64
    p % 2^32 + 2^32 * (m % 2^32) +
      2^64 * (if m < r then (v + 4294967296) % 2^64 else v) =
      p + 2^32*(q+r) + 2^64*s := by
  dsimp only
  have ht : q+p/2^32 < 2^64 := by omega
  have hv : s+((q+p/2^32+r) % 2^64)/2^32 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hv]
  split <;> omega

theorem product_exact (a b : U) :
    (product a b).1.val + 2^64 * (product a b).2.val = a.val*b.val := by
  let p := mul32 a b
  let q := mul32 a (shr b)
  let r := mul32 (shr a) b
  let s := mul32 (shr a) (shr b)
  let m := plus (plus q (shr p)) r
  let v := plus s (shr m)
  have all : p.val + 2^32*(q.val+r.val) + 2^64*s.val = a.val*b.val := by
    simp only [p,q,r,s,mul32_val,shr_low]
    exact combine a b
  have hq : q.val ≤ 18446744065119617025 := by
    unfold q
    rw [mul32_val]
    exact product_bound (low_lt _) (low_lt _)
  have hs : s.val ≤ 18446744065119617025 := by
    unfold s
    rw [mul32_val]
    exact product_bound (low_lt _) (low_lt _)
  have cap : p.val + 2^32*(q.val+r.val) + 2^64*s.val < 2^128 := by
    rw [all]
    exact Lazy.prod_lt _ _
  change (bitOr (bitAnd p eps) (shl m)).val + 2^64 *
    (maskAdd v (lt m r) v base).val = _
  rewrite [joined,maskAdd_lt,base_eq,← all]
  have hm : m.val = ((q.val+p.val/2^32) % 2^64 + r.val) % 2^64 := by
    unfold m
    rw [plus_val,plus_val,shr_val]
    rfl
  have hv : v.val = (s.val + m.val/2^32) % 2^64 := by
    unfold v
    rw [plus_val,shr_val]
    rfl
  rewrite [low32,low32,hv,hm]
  exact product_nats _ _ _ _ hq p.isLt r.isLt hs cap

end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Simd
