import FormalProof4FHE.LWE.GSWOneCircularNativeSparseSecurity

/-! # A single high mask digit for each selected row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
open Prediction

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)

local notation "Q" => ZMod (modulus k)

local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "GroupN" => Finset (Fin (dimension k))

variable {r : ℕ}

local notation "W" => width k
open TFHE.NoiseBounds

/-- Each relevant column is assigned to its reference. Unaffected
columns are their own singletons. -/
def source (I : GroupN) (c : Fin M) : Fin M :=
  match address k c with
  | none => c
  | some a => if relevant k I a then reference k a.1 a.2.1 else c

def scaleAt (I : GroupN) (c : Fin M) : ℕ :=
  match address k c with
  | none => 0
  | some a => if relevant k I a then 2^(a.2.2.val-cutoff k) else 0

theorem scale_le (I : GroupN) (c : Fin M) :
    scaleAt k I c ≤ 2^(W-cutoff k) := by
  unfold scaleAt
  cases address k c with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases h : relevant k I a
    · simp only [ite_eq_left h]
      exact Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.sub_le_sub_right (show a.2.2.val ≤ W from a.2.2.isLt.le) _)
    simp [h]

theorem source_self (I : GroupN) (i j : Fin N) :
    source k I (reference k i j) = reference k i j := by
  unfold source reference
  simp only [address_pair,min_eq_left (min_le_max : min i j ≤ max i j),
    max_eq_right (min_le_max : min i j ≤ max i j)]
  by_cases h : relevant k I (min i j,max i j,baseLevel k) <;> simp [h] <;> rfl

theorem reference_scale (I : GroupN) (i j : Fin N)
    (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) :
    scaleAt k I (reference k i j) = 1 := by
  have ha : relevant k I (min i j,max i j,baseLevel k) := by
    rcases lt_or_gt_of_ne hn with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact ⟨hi,hj,hn,le_rfl⟩
    rw [min_eq_right h.le,max_eq_left h.le]
    exact ⟨hj,hi,hn.symm,le_rfl⟩
  unfold scaleAt reference
  simp only [address_pair,ite_eq_left ha]
  simp [baseLevel]

theorem upper_eq (I : GroupN) (s : Ks) (c : Fin M) :
    upperPart k I s c = (scaleAt k I c : Q) * upperPart k I s (source k I c) := by
  have he := congrFun (cancel_upper k I s) c
  simp only [Pi.zero_apply,expose] at he
  unfold scaleAt source
  cases h : address k c with
  | none => simpa [h] using he
  | some a =>
    by_cases ha : relevant k I a
    · simp only [h,ite_eq_left ha] at he ⊢
      by_cases hr : c = reference k a.1 a.2.1
      · have hl : 2^(a.2.2.val-cutoff k) = 1 := by
          have hm := reference_scale k I _ _ ha.1 ha.2.1 ha.2.2.1
          rw [← hr] at hm
          simpa only [scaleAt,h,ite_eq_left ha] using hm
        rw [hl,hr,Nat.cast_one,one_mul]
      simp only [ite_eq_right hr] at he
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact sub_eq_zero.mp he
    simpa [ha,h] using he

/-- Keep a collection of whole reference classes. -/
def retain (I : GroupN) (L : Finset (Fin M)) (b : Body) : Body :=
  fun c ↦ if source k I c ∈ L then b c else 0

theorem expose_retain (I : GroupN) (L : Finset (Fin M)) (b : Body) :
    expose k I (retain k I L b) = retain k I L (expose k I b) := by
  funext c
  unfold expose
  cases h : address k c with
  | none => simp [retain,h]
  | some a =>
    by_cases ha : relevant k I a
    · have hh : source k I c = reference k a.1 a.2.1 := by simp [source,h,ha]
      simp only [retain,h,ite_eq_left ha,hh,source_self]
      by_cases ht : reference k a.1 a.2.1 ∈ L <;> simp [ht]
    simp [retain,h,ha]

theorem hide (I : GroupN) (L : Finset (Fin M)) (s : Ks) :
    expose k I (retain k I L (upperPart k I s)) = 0 := by
  rw [expose_retain,cancel_upper]
  funext c
  simp [retain]

/-! ## The original parameter family has room for the scaled offset -/

open Mini.Remix (atRoot)
local notation "im" => HelperEntropy.Image k
local notation "pub" => publicSamples k
open Mini.Remix (square_bound)
local notation "idx" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "V" => ZMod (modulus (atRoot k))
local notation "ScaleOK" => (atRoot k ≤ k)
open NativeCube (lowBits)
local notation "mag" => LatticeCrypto.centeredRepr

theorem room (hk : ScaleOK) (hr : r ≤ idx) :
    (W-cutoff k) + (W-width idx+r) ≤ cutoff k := by
  have h1 : width idx ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have h2 : 4*(k+1)+idx ≤ width idx := by
    have h3 := square_bound k
    change 4*(k+1)+idx ≤ (idx+1)^2
    nlinarith
  change (W - (W-2*(k+1))) + (W-width idx+r) ≤ W - 2*(k+1)
  omega

theorem digit_le (hk : ScaleOK) (hr : r ≤ idx) (I : GroupN) (c : Fin M) :
    scaleAt k I c * (padding k * 2^r) ≤ GSWOneCircular.weight k := by
  refine (Nat.mul_le_mul_right _ (scale_le k I c)).trans ?_
  unfold padding
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (room k hk hr)

theorem high_nat (hk : ScaleOK) (m : ℕ) :
    high (modulus_split k hk) (m : V) = ((padding k*m:ℕ):Q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : high (modulus_split k hk) 1 = (padding k:Q) := by
      have hp : 1 < modulus idx := by
        rw [show modulus idx = 2^width idx by unfold modulus; rfl]
        exact one_lt_pow₀ (by decide) (by unfold width scale; positivity)
      change ((padding k*(1:V).val:ℕ):Q) = _
      rw [show (1:V).val = 1 by simpa using ZMod.val_natCast_of_lt hp,mul_one]
    rw [Nat.cast_succ,map_add,ih,he,Nat.mul_succ,Nat.cast_add]

theorem locate (hk : ScaleOK) (I : GroupN) (s : Ks) (t : Fin M) :
    ∃ z : im, ∀ i, high (modulus_split k hk) (z i) = upperPart k I s t := by
  let m := ((NativeHints.body k I s t - StoredParity.signal (native k) pub s t).val / 2^cutoff k)
  have hh : W-width idx ≤ cutoff k := by
    have := room k hk (Nat.zero_le idx)
    omega
  refine ⟨fun _ ↦ -((2^(cutoff k - (W-width idx))*m : ℕ) : V),fun _ ↦ ?_⟩
  rw [map_neg,high_nat k hk,← mul_assoc]
  unfold padding
  rw [← pow_add,Nat.add_sub_of_le hh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,upper_apply]

def coordinate : Fin D := ⟨0,by have := dimension_ge idx; omega⟩

/-- For one reference t, a single high digit determines the change
at every level and in both orders. -/
def digit (hk : ScaleOK) (I : GroupN) (t : Fin M) : im →+ (Body) where
  toFun z c := if source k I c = t then
    (scaleAt k I c:Q) * high (modulus_split k hk) (z (coordinate k)) else 0
  map_zero' := by ext; simp
  map_add' := by
    intro x y
    funext c
    simp only [Pi.add_apply,map_add,mul_add]
    split <;> simp

theorem digit_bound (hk : ScaleOK) (hr : r ≤ idx) (I : GroupN) (t : Fin M)
    (b : im) (c : Fin M) :
    (mag (digit k hk I t (lowBits k r b) c)).natAbs ≤ GSWOneCircular.weight k := by
  simp only [digit,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split
  · refine (centeredRepr_mul_natAbs_le _ _).trans (le_trans
      (Nat.mul_le_mul (centeredRepr_natCast_natAbs_le _)
        ((high_bound (modulus_split k hk) _).trans (Nat.mul_le_mul_left _ ?_)))
      (digit_le k hk hr I c))
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (by positivity)).le
  simpa only [Nat.cast_zero] using
    (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (GSWOneCircular.weight k))

theorem next_retain (hk : ScaleOK) (I : GroupN) (L : Finset (Fin M)) (s : Ks)
    {t : Fin M} (ht : t ∉ L) :
    ∃ z, retain k I (insert t L) (upperPart k I s) =
      retain k I L (upperPart k I s) + digit k hk I t z := by
  obtain ⟨z,hz⟩ := locate k hk I s t
  refine ⟨z,?_⟩
  funext c
  by_cases hc : source k I c = t
  · simp only [retain,hc,Finset.mem_insert,ht,true_or,ite_true,ite_false,Pi.add_apply,
      digit,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hz,zero_add]
    exact (upper_eq k I s c).trans (by rw [hc])
  simp [retain,digit,hc]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
