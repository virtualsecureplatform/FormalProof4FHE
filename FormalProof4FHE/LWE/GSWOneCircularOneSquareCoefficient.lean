import FormalProof4FHE.LWE.GSWOneCircularHighWordSecurity

/-! # One square with the desired product in its upper word -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OneSquare
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (low)
open FreeSet (aux rounds)

open OuterPacking (scatter)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)
open OneProduct (product)

/-! ## The upper word of a square of two separated linear forms -/

section

variable {q : ℕ} [NeZero q]
local notation "G" => ZMod (q^2)

omit [NeZero q] in
theorem expand (c u v : ℕ) :
    (c:G) * ((v:G) + (q:G)*u)^2 =
      ((c*v^2:ℕ):G) + HighWord.elevate ((2*c*u*v:ℕ) : ZMod q) := by
  rw [← HighWord.multiple]
  push_cast
  have hz : (q:G)^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  linear_combination (c:G) * (u:G)^2 * hz

theorem low (x : ℕ) (hx : x < q) : hi (q := q) (x:G) = 0 := by
  rw [HighWord.hi,WordPacking.natCast (dvd_refl (q^2)),pow_one,Nat.div_eq_of_lt hx,Nat.cast_zero]

theorem square (c u v : ℕ) (h : c*v^2 < q) :
    hi (q := q) ((c:G)*((v:G)+(q:G)*u)^2) = ((2*c*u*v:ℕ) : ZMod q) := by
  rw [OneSquare.expand,HighWord.add_parts,HighWord.hi_join,low _ h,zero_add]

end

section

variable {p d : ℕ} [NeZero p]

theorem dense (hp : 1 < p) (s : Bits d) : scatter p 1 s < p^d := by
  have hone : (1:ZMod p).val = 1 := by
    rw [← Nat.cast_one (R := ZMod p),ZMod.val_natCast,Nat.mod_eq_of_lt hp]
  let x : Fin d → ZMod p := fun i ↦ if s i then 1 else 0
  have he : scatter p 1 s = WordPacking.number x 0 := by
    rw [scatter,WordPacking.number,mul_zero,add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hs : s i <;> simp [x,hs,hone]
  rw [he]
  exact (Nat.div_eq_zero_iff.mp (WordPacking.tail x 0)).resolve_left
    (pow_pos (NeZero.pos p) d).ne'

theorem below (hp : 1 < p) (s : Bits d) (hd : 3 ≤ d) {c : ℕ} (hc : c < p) :
    c * (scatter p 1 s)^2 < p^(d*d) := by
  calc
    _ ≤ c * (p^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dense hp s).le 2)
    _ < p * (p^d)^2 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = p^(d*2+1) := by rw [pow_succ' p (d*2),pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (NeZero.pos p) (by nlinarith)

end

/-! ## A square with the prescribed product in its high word -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

def coefficient := (p - 2^b)/2

def linear (s : Ks) : G := (scatter p 1 s : ℕ) + ((Q:ℕ):G) * (scatter p d s : ℕ)

def term (s : Ks) : G := (coefficient k : G) * (linear k s)^2

theorem modulus_eq : p = 2^w := by unfold modulus; rfl

theorem pos : 0 < w := by unfold width scale; positivity

theorem twice : 2 * coefficient k = (-H).val := by
  have hw := pos k
  have ep : 2^b ≤ p := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (IntervalTriangle.widths k).2.1).trans_eq (modulus_eq k).symm
  have hh : ((p-2^b:ℕ):ZMod p) = -H := by
    rw [Nat.cast_sub ep,ZMod.natCast_self,zero_sub,Nat.cast_pow,Nat.cast_ofNat]
  have hv : (-H).val = p - 2^b := by
    rw [← hh,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos _) (by positivity))]
  rw [hv]
  apply Nat.two_mul_div_two_of_even
  rw [even_iff_two_dvd,modulus_eq]
  exact Nat.dvd_sub (dvd_pow_self 2 hw.ne') (dvd_pow_self 2 (by omega))

theorem upper (hd : 3 ≤ d) : (hi ∘ term k) = product k := by
  have hc : coefficient k < p := (Nat.div_le_self _ _).trans_lt
    (Nat.sub_lt (NeZero.pos _) (by positivity))
  have hp : 1 < p := by
    rw [modulus_eq]
    exact one_lt_pow₀ (by decide) (pos k).ne'
  funext s
  rw [Function.comp_apply,term,linear,square _ _ _ (below hp s hd hc),twice,OneProduct.factor]
  push_cast
  rfl

theorem large : ∀ᶠ i in atTop, 3 ≤ aux i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 2)] with i hi
  have hw := pos i
  change 3 ≤ 2*rounds i * width (FreeSet.index i)
  exact (show 3 ≤ 2*rounds i by omega).trans (Nat.le_mul_of_pos_right _ hw)

end

end FormalProof4FHE.LWE.GSWOneCircular.OneSquare
