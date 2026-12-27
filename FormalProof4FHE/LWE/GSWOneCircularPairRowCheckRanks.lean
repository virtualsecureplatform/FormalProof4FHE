import FormalProof4FHE.LWE.GSWOneCircularPairRowCheckObserver

/-! # An exact rank comparison across all pivots -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairRowCheck
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open NativePublic (rowMask row_phase)
open PairMarginal (value)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeRadix (coefficient onBit)

/-! ## Changing the pivot does not remove the high rank -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k
local notation "Obs" => HelperEntropy.Observation k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

theorem wide (hk : 1 ≤ k) : 2 < modulus k := by
  rw [show modulus k = 2^width k by unfold modulus; rfl]
  have hw : 2 ≤ width k := by
    change 2 ≤ (k+1)^2
    nlinarith
  exact lt_of_lt_of_le (by decide : 2 < (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) hw)

theorem double (hk : 1 ≤ k) : Function.Injective (fun s : Ks ↦ sig s + sig s) := by
  intro s t ht
  funext i
  have he := congrArg (fun v : Y ↦ (v (levelRow k (i,0) (low k))).val) ht
  let j := levelRow k (i,0) (low k)
  change (sig s j + sig s j).val = (sig t j + sig t j).val at he
  simp only [j,ZMod.val_add,bit] at he
  cases hs : s i <;> cases hu : t i <;> simp [hs,hu,onBit,Nat.mod_eq_of_lt (wide k hk)] at he ⊢

theorem other (hk : 1 ≤ k) (p q : I) (hp : p ≠ q) :
    (Matrix.of (PairRank.both k (test k p) q)).rank = Fintype.card (Ks) := by
  apply full _ (fun t : Ks ↦ ((rowMask p (sig t + sig t),0) : Obs))
  intro s t
  have hb (v : Y) : rowMask q v p = 0 := by
    funext j
    simp [NativePublic.rowMask,hp,Pi.single_eq_of_ne]
  simp only [PairRank.both,PairTranslation.read,NativePublic.offset,ite_true,
    Prod.mk_add_mk,score,zero_add]
  have hx : (rowMask p (sig t+sig t) + rowMask q (sig s)) p = sig t + sig t := by
    change rowMask p (sig t+sig t) p + rowMask q (sig s) p = _
    rw [row,hb,add_zero]
  have he : sig t + sig t = sig s + sig s ↔ t = s := (double k hk).eq_iff
  simp only [hx,he]
  by_cases hs : s = t
  · subst t; simp
  simp [hs,Ne.symm hs]

theorem all (hk : 1 ≤ k) (p q : I) : ¬ PairRank.OneRow k (test k p) q := by
  by_cases h : p = q
  · subst q
    exact excess k p
  unfold PairRank.OneRow
  rw [other k hk p q h]
  have he : Fintype.card (Ks) = 2^N := by simp [Bits]
  have hn : 0 < N := by rw [dim_formula]; positivity
  have hl : Cap < N :=
    Nat.sub_lt hn (by positivity)
  have hx : 2^Cap < 2^N := Nat.pow_lt_pow_right (by decide) hl
  omega

end

/-! ## Averaging lowers the rank to one -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

noncomputable def common : ℝ := 𝔼 y : Y, if y = 0 then (1:ℝ) else 0

theorem same (p : I) (s : Ks) (X : Obs) :
    PairMarginal.means k (test k p) p s X = common k := by
  simp only [PairMarginal.means]
  split
  · exact Fintype.expect_equiv (Equiv.addRight (X.2-X.1 p+sig s)) _ _
      (fun u ↦ entry k p X u _)
  exact Fintype.expect_equiv (Equiv.addLeft (X.2+sig s)) _ _ (fun v ↦ entry k p X _ v)

theorem common_pos : 0 < common k := by
  rw [common,Fintype.expect_eq_sum_div_card]
  exact div_pos (by simp) (by positivity)

theorem constant_rank {X Z : Type} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    (F : X → Z → ℝ) (c : ℝ) (hc : 0 < c) (h : ∀ x z, F x z = c) :
    (Matrix.of F).rank = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [Fintype.card_unit] using NativeProtocol.factor_rank F
      (fun _ _ ↦ c) (fun (_ : Unit) _ ↦ 1) (fun x z ↦ by simp [h])
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨z⟩ := ‹Nonempty Z›
  have ht := NativeProtocol.pull_rank F (fun _ : Unit ↦ x) (fun _ : Unit ↦ z)
  have he : (Matrix.of fun (_ _ : Unit) ↦ F x z).det ≠ 0 := by
    rw [Matrix.det_unique,Matrix.of_apply,h]
    exact hc.ne'
  rw [Matrix.rank_of_det_ne_zero he,Fintype.card_unit] at ht
  exact ht

theorem averaged (p : I) :
    (Matrix.of (PairMarginal.means k (test k p) p)).rank = 1 :=
  constant_rank _ _ (common_pos k) (same k p)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRowCheck
