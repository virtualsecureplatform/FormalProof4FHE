import FormalProof4FHE.LWE.GSWOneCircularStoredParityPlanted

/-! # One public body bit per check, with no control rows used by the verifier -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.TopBit
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k
local notation "H" => modulus k / 2
local notation "r" => wideRadius k

def tag (z : R) : Bool := decide (z.val < H)

theorem even : q = H + H := by
  have h : 2 ∣ q := by
    unfold modulus
    exact dvd_pow_self _ (by unfold scale; positivity)
  omega

theorem flip (z : R) : tag k (z + (↑H : R)) = !(tag k z) := by
  have he := even k
  have hv := z.val_lt
  have hu : (↑H : R).val = H := ZMod.val_natCast_of_lt (by omega)
  unfold tag
  by_cases h : z.val + (↑H : R).val < q
  · rw [ZMod.val_add_of_lt h,hu]
    simp [show ¬ z.val + H < H by omega,show z.val < H by omega]
  rw [ZMod.val_add_of_le (le_of_not_gt h),hu]
  simp [show z.val + H - q < H by omega,show ¬ z.val < H by omega]

noncomputable def miss (e z : R) : ℝ := if tag k (z+e) = tag k z then 0 else 1

def edge (z : R) := (centeredRepr z).natAbs ≤ r

theorem near (e z : R) (he : (centeredRepr e).natAbs ≤ r)
    (h : tag k (z+e) ≠ tag k z) : edge k z ∨ edge k (z - (↑H : R)) := by
  have hq := even k
  have hz := z.val_lt
  have hv := e.val_lt
  have hu : (↑H : R).val = H := ZMod.val_natCast_of_lt (by omega)
  rw [centeredRepr_eq_valMinAbs,ZMod.valMinAbs_def_pos] at he
  have hc : (z - (↑H : R)).val = z.val + q - H - (if H ≤ z.val then q else 0) := by
    have ha : z - (↑H : R) = z + ↑H := by
      symm
      rw [eq_sub_iff_add_eq,add_assoc,← Nat.cast_add,← hq,ZMod.natCast_self,add_zero]
    rw [ha]
    by_cases hlt : z.val + (↑H : R).val < q
    · rw [ZMod.val_add_of_lt hlt,hu]; split <;> omega
    rw [ZMod.val_add_of_le (le_of_not_gt hlt),hu]; split <;> omega
  simp only [tag,ne_eq,decide_eq_decide] at h
  unfold edge
  rw [centeredRepr_eq_valMinAbs,centeredRepr_eq_valMinAbs,
    ZMod.valMinAbs_def_pos,ZMod.valMinAbs_def_pos,hc]
  by_cases ha : z.val + e.val < q
  · rw [ZMod.val_add_of_lt ha] at h
    split_ifs at * <;> omega
  rw [ZMod.val_add_of_le (le_of_not_gt ha)] at h
  split_ifs at * <;> omega

noncomputable def indicator (a z : R) : ℝ :=
  if (centeredRepr (z-a)).natAbs ≤ r then 1 else 0

theorem window (a : R) :
    (𝔼 z, indicator k a z) ≤ (2*(r:ℝ)+1)/q := by
  have h := GSWQuadraticPreimageRowSupport.card_verification_window_le r a
  rw [Fintype.card_subtype] at h
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  unfold indicator
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem error (hk : 1 ≤ k) (e : R) (he : (centeredRepr e).natAbs ≤ r) :
    (𝔼 z, miss k e z) ≤ 3 * (1/2:ℝ)^k := by
  have hz (z : R) : miss k e z ≤ indicator k 0 z + indicator k (↑H) z := by
    unfold miss indicator
    rw [sub_zero]
    split
    · split_ifs <;> norm_num
    next ht =>
      rcases near k e z he ht with h|h <;> unfold edge at h <;> rw [ite_eq_left h] <;>
        split_ifs <;> norm_num
  refine (Finset.expect_le_expect fun z _ ↦ hz z).trans ?_
  rw [Finset.expect_add_distrib]
  refine (add_le_add (window k _) (window k _)).trans ?_
  have hp : 0 < r := by unfold wideRadius GSWOneCircular.weight radius; positivity
  have hq : (q:ℝ) = (2:ℝ)^k * 2 * (r:ℝ) := by
    exact_mod_cast (show q = 2^k * 2 * r by rw [← radius_eq k hk,scale,pow_succ])
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hp
  rw [hq,one_div,inv_pow]
  field_simp
  linarith

abbrev length (j : ℕ) := dimension j + j

local notation "L" => length k

def slot (j : Fin L) : Fin (publicSamples k) :=
  ⟨j.val + 1, by
    have h : N + 1 ≤ growth k :=
      Nat.le_mul_of_pos_right _ (by unfold scale; positivity)
    unfold publicSamples
    have hj : j.val < N + k := j.isLt
    omega⟩

def row (j : Fin L) : Fin M :=
  Fin.castAdd (GSWQuadraticPreimageGSW.columns (native k) N) (slot k j)

theorem injective : Function.Injective (row k) := by
  intro a b h
  have hh : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (Nat.add_right_cancel hh)

theorem different (j : Fin L) : row k j ≠ j₀ := by
  intro h
  have hh : j.val + 1 = 0 := congrArg Fin.val h
  omega

theorem plain (s : Secret k) (j : Fin L) :
    StoredParity.signal (native k) (publicSamples k) s (row k j) = 0 :=
  GSWMixedRandomization.jointSignal_public (TFHE.Gadget.Base.gadget (native k))
    (binaryEmbed s) (slot k j)

def phase (s : Secret k) (A : AType) (j : Fin L) := (binaryEmbed s ᵥ* A) (row k j)

theorem uniform (s : Secret k) (hs : s ≠ Swap.fallback k) (j : Fin L) (F : R → ℝ) :
    (𝔼 A, F (phase k s A j)) = 𝔼 z, F z := by
  have h := Rigidity.Public.uniform_difference s (Swap.fallback k) hs (0 : Body k)
    (fun b ↦ F (b (row k j)))
  have he : (binaryEmbed (Swap.fallback k) : Fin N → R) = 0 := by
    funext i; simp [Swap.fallback,binaryEmbed]
  simp only [he,zero_vecMul,sub_zero,add_zero] at h
  refine h.trans ?_
  have hg (a : R) : (𝔼 b : Body k, F (b (row k j) + a)) =
      𝔼 b : Body k, F (b (row k j)) :=
    Fintype.expect_equiv (Equiv.addRight (fun _ ↦ a : Body k)) _ _ fun b ↦ rfl
  calc
    _ = 𝔼 a, 𝔼 b : Body k, F (b (row k j) + a) := by
      simp only [hg,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have hf (b : Body k) : (𝔼 a, F (b (row k j) + a)) = 𝔼 z, F z :=
        Fintype.expect_equiv (Equiv.addLeft (b (row k j))) _ _ fun _ ↦ rfl
      simp only [hf,Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.TopBit
