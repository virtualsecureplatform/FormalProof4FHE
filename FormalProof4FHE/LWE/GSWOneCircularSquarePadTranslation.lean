import FormalProof4FHE.LWE.GSWOneCircularOneSquareSecurity

/-! # A permutation pad with a linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SquarePad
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

open FreeSet (aux)

open OuterPacking (scatter)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OneSquare (term coefficient)

/-! ## A quadratic permutation for the double-width response -/

section

variable {q : ℕ} [NeZero q]

def pad (c : ℕ) (u : ZMod q) := u + (c:ZMod q)*u^2

omit [NeZero q] in
theorem cancel {w c : ℕ} (hq : q = 2^w) (hc : Even c) (x : ZMod q) :
    ∃ z : ZMod q, 1 = (1 + (c:ZMod q)*x)*z := by
  let y := 1 + (c:ZMod q)*x
  refine ⟨IntervalCover.Circuit.Gates.Elimination.inverse y w, ?_⟩
  have h := IntervalCover.Circuit.Gates.Elimination.identity y w
  have htwo : (2:ZMod q)^w = 0 := by
    rw [← Nat.cast_ofNat,← Nat.cast_pow,← hq,ZMod.natCast_self]
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp hc
  have he : 1-y = (2:ZMod q)*(-(m:ZMod q)*x) := by
    unfold y
    rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he,mul_pow,htwo,zero_mul] at h
  exact sub_eq_zero.mp h

noncomputable def perm {w c : ℕ} (hq : q = 2^w) (hc : Even c) : Equiv.Perm (ZMod q) :=
  Equiv.ofBijective (pad c) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y h
    obtain ⟨z,hz⟩ := cancel hq hc (x+y)
    apply sub_eq_zero.mp
    calc
      x-y = (x-y)*1 := (mul_one _).symm
      _ = (pad c x - pad c y)*z := by rw [hz]; unfold pad; ring
      _ = 0 := by rw [h,sub_self,zero_mul],rfl⟩)

end
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "w" => width (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

theorem even : Even (coefficient k) := by
  unfold coefficient
  rw [OneSquare.modulus_eq]
  have hw := OneSquare.pos k
  by_cases hw' : w = 1
  · rw [hw']
    decide
  have ht : 2^2 ∣ 2^w - 2^b :=
    Nat.dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  obtain ⟨m,hm⟩ := ht
  rw [hm]
  exact ⟨m,by omega⟩

noncomputable def shufflePad : Equiv.Perm G :=
  perm (show Q^2 = 2^(w*L*2) by rw [OneSquare.digits,← pow_mul]) (even k)

end

/-! ## Translating the public row by a fixed hint -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "BigRow" => (Fin (aux k) → ZMod
  (((modulus (FreeSet.index k))^(aux k * aux k))^2)) ×
  ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Vec" => Fin (aux k) → ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

def weights : Vec := fun i ↦ ((p:ℕ):G)^(1*i.val) + ((Q:ℕ):G)*((p:ℕ):G)^(d*i.val)

theorem dot (s : Ks) : binaryEmbed s ⬝ᵥ weights k = OneSquare.linear k s := by
  unfold OneSquare.linear scatter dotProduct
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> simp [weights,binaryEmbed,hs]

def slope (h : G) : Vec := (1 + 2*(coefficient k:G)*h) • weights k

def write (h : G) (X : BigRow) : BigRow :=
  (X.1 - slope k h,X.2 + pad (coefficient k) h)

def decode (h : G) (X : BigRow) : BigRow :=
  (X.1 + slope k h,X.2 - pad (coefficient k) h)

def translation (h : G) : Equiv.Perm (BigRow) where
  toFun := write k h
  invFun := decode k h
  left_inv X := by simp [decode,write]
  right_inv X := by simp [decode,write]

theorem complete (h : G) (s : Ks) (a : Vec) (z : G) :
    (a - slope k h,RadixDrift.sum s (a - slope k h) (pad (coefficient k) (h+OneSquare.linear k s))+z) =
    write k h (a,RadixDrift.sum s a (term k s)+z) := by
  unfold write RadixDrift.sum
  simp only [dotProduct_sub,slope,dotProduct_smul,dot,smul_eq_mul,Prod.mk.injEq,true_and]
  unfold pad term
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.SquarePad
