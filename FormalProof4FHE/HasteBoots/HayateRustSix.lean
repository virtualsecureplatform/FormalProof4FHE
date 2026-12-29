module
public import FormalProof4FHE.HasteBoots.HayateLeaves

@[expose] public section
/-!
# The six unrolled Goldilocks convolutions

Upper terms are accumulated first, multiplied by seven, and then
added to the lower part. This is the order of the Rust products.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSix

open HayateGoldSix (K basis sextic basis_power)
open HayateLeaves (Sextic decode)
open NativeFields (Goldilocks)
open WhirMultiProof (baseValue)
open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

abbrev Coordinates (R : Type) := Fin 6 → R

def combine {R : Type} [CommRing R] (x y : Coordinates R) : Coordinates R :=
  ![(x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2 + x 5 * y 1) * 7 + x 0 * y 0,
    (x 2 * y 5 + x 3 * y 4 + x 4 * y 3 + x 5 * y 2) * 7 + x 0 * y 1 + x 1 * y 0,
    (x 3 * y 5 + x 4 * y 4 + x 5 * y 3) * 7 + x 0 * y 2 + x 1 * y 1 + x 2 * y 0,
    (x 4 * y 5 + x 5 * y 4) * 7 + x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0,
    (x 5 * y 5) * 7 + x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0,
    x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1 + x 5 * y 0]

def eval {R : Type} [CommRing R] (x : Coordinates R) (r : R) :=
  x 0 + x 1 * r + x 2 * r^2 + x 3 * r^3 + x 4 * r^4 + x 5 * r^5

theorem multiply {R : Type} [CommRing R] (x y : Coordinates R) {r : R} (hr : r^6 = 7) :
    eval (combine x y) r = eval x r * eval y r := by
  simp [eval,combine]
  linear_combination -((x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2 + x 5 * y 1) +
    (x 2 * y 5 + x 3 * y 4 + x 4 * y 3 + x 5 * y 2) * r^1 +
    (x 3 * y 5 + x 4 * y 4 + x 5 * y 3) * r^2 +
    (x 4 * y 5 + x 5 * y 4) * r^3 +
    (x 5 * y 5) * r^4) * hr

def up (x : Coordinates Goldilocks) : Coordinates K :=
  fun i => algebraMap Goldilocks K (x i)

def values (x : Sextic) : Coordinates Goldilocks := baseValue ∘ x

theorem expand (a : Sextic) : decode a =
    eval (up (values a)) (AdjoinRoot.root sextic) := by
  rw [decode,Module.Basis.equivFun_symm_apply]
  simp [basis_power,Algebra.smul_def,Fin.sum_univ_succ,up,values,eval]
  ring

theorem map_combine (x y : Coordinates Goldilocks) :
    up (combine x y) = combine (up x) (up y) := by
  funext i
  fin_cases i <;> simp [combine,up,map_ofNat]

theorem extension {a b c : Sextic} (h : values c = combine (values a) (values b)) :
    decode c = decode a * decode b := by
  rw [expand,expand,expand,h,map_combine]
  apply multiply
  have root := root_X_pow_sub_C_pow 6 (7 : Goldilocks)
  simpa only [sextic,map_ofNat] using root

end
end FormalProof4FHE.HasteBoots.HayateRustSix
