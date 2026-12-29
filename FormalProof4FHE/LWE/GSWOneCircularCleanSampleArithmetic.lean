import FormalProof4FHE.LWE.GSWOneCircularOrdinaryChallengeSecurity

/-! # Isolating an exact inner product by a random odd multiplier -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanSample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## Odd rescaling and small nonzero error differences -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

def odd (x : R) : R := 1 + 2*x

theorem unit (x : R) : IsUnit (odd x) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨W,?_⟩
  rw [mul_pow,← Nat.cast_ofNat,← Nat.cast_pow,show 2^W = modulus k by unfold modulus; rfl,
    ZMod.natCast_self,zero_mul]

noncomputable def perm (x : R) : V ≃ V :=
  Equiv.ofBijective ((odd x) • ·)
    (by
      obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp (unit x)
      exact (show Function.Bijective ((odd x) • · : V → V) from
        ⟨Function.LeftInverse.injective (g := (y • ·))
          (fun a ↦ by dsimp; rw [smul_smul,mul_comm,hy,one_smul]),
         fun a ↦ ⟨y • a,by dsimp; rw [smul_smul,hy,one_smul]⟩⟩))

theorem divisible {r m : ℕ} (hr : r < W) (hm : 0 < m) (hs : m ≤ 2^r) :
    (m : R) ∣ (2 : R)^r := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hm' : m < modulus k :=
    hs.trans_lt ((Nat.pow_lt_pow_right (by decide : 1 < 2) hr).trans_eq hq.symm)
  have hg : Nat.gcd m (modulus k) ∣ 2^r := by
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hq ▸ Nat.gcd_dvd_right m (modulus k) : Nat.gcd m (modulus k) ∣ 2^W)
    have ht := (Nat.gcd_le_left (modulus k) hm).trans hs
    rw [hi] at ht ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht)
  obtain ⟨u,hu⟩ := hg
  refine ⟨(m:R)⁻¹ * u,?_⟩
  rw [← mul_assoc,ZMod.mul_inv_eq_gcd,ZMod.val_natCast_of_lt hm',← Nat.cast_mul,← hu,
    Nat.cast_pow,Nat.cast_ofNat]

def candidate (B : ℕ) (i : Fin (2*B+1)) : R := i.val - (B:R)

theorem hit {e : R} {B : ℕ} (he : (mag e).natAbs ≤ B) :
    ∃ i : Fin (2*B+1), e = candidate B i := by
  let i : Fin (2*B+1) := ⟨(mag e+B).toNat,by omega⟩
  have hh : (i.val:ℤ) - B = mag e := by dsimp [i]; omega
  refine ⟨i,?_⟩
  simpa only [candidate,Int.cast_sub,Int.cast_natCast,← LatticeCrypto.centeredRepr_intCast] using
    congrArg (fun z : ℤ ↦ (z : R)) hh.symm

theorem wrong {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r)
    (i j : Fin (2*B+1)) (h : i ≠ j) :
    (2:R)*(candidate B i - candidate B j) ∣ (2:R)^(r+1) := by
  rw [pow_succ',candidate,candidate,sub_sub_sub_cancel_right]
  apply mul_dvd_mul_left
  rcases lt_or_gt_of_ne h with ht|ht
  · rw [← neg_sub,neg_dvd,← Nat.cast_sub ht.le]
    exact divisible hr (by omega) (by omega)
  rw [← Nat.cast_sub ht.le]
  exact divisible hr (by omega) (by omega)

end

/-! ## Cancellation for every wrong error guess -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "menu" B:arg => Fin (2*B+1)
local notation "rate" B:arg => (((2*B+1:ℕ) : ℝ))⁻¹

theorem unchanged (z h : R) (hz : 2*z ∣ h) (F : R → ℝ) (u : R) :
    (𝔼 x, F (odd x*z + h*u)) = 𝔼 x, F (odd x*z) := by
  obtain ⟨v,rfl⟩ := hz
  refine Fintype.expect_equiv (Equiv.addRight (v*u)) _ _ fun x ↦ congrArg F ?_
  simp only [odd,Equiv.coe_addRight]
  ring

theorem cancel (z h : R) (hz : 2*z ∣ h) (F : R → ℝ) :
    (𝔼 x, (F (odd x*z) - 𝔼 u, F (odd x*z+h*u))) = 0 := by
  rw [Finset.expect_sub_distrib,Finset.expect_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x u : R ↦ F (odd x*z+h*u))]
  simp_rw [unchanged z h hz F]
  rw [Finset.expect_const Finset.univ_nonempty,sub_self]

theorem isolate {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    {e : R} (he : (mag e).natAbs ≤ B) (F : R → ℝ) :
    (𝔼 j : menu B, 𝔼 x, (F (odd x*(e-candidate B j)) -
      𝔼 u, F (odd x*(e-candidate B j)+h*u))) =
      rate B * (F 0 - 𝔼 u, F (h*u)) := by
  obtain ⟨i,rfl⟩ := hit he
  rw [Finset.expect_eq_sum_div_card,Finset.sum_eq_single i]
  · simp only [sub_self,mul_zero,zero_add,Finset.expect_const Finset.univ_nonempty,
      Finset.card_univ,Fintype.card_fin,div_eq_inv_mul]
  · exact fun j _ hj ↦ cancel _ _ ((wrong hr hB i j hj.symm).trans hd) F
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanSample
