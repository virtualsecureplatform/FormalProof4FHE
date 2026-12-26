import FormalProof4FHE.LWE.GSWOneCircularNativeCarrySecurity

/-! # Probability of a carry across an omitted block of bits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRedact
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (reference address expose observeBody response body_formula)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW

/-! ## Crossing an upper digit boundary by one step -/

section

variable {q h m : ℕ} [NeZero q]
local notation "Q" => ZMod q

def coarse (h m : ℕ) (x : Q) := x.val / h / m

def change (h m : ℕ) (z x : Q) : ℝ := if coarse h m x = coarse h m (x+z) then 0 else 1

noncomputable def cost (h m : ℕ) (z : Q) := 𝔼 x, change h m z x

theorem unchanged (h m : ℕ) : cost h m (0:Q) = 0 := by simp [cost,change]

theorem opposite (h m : ℕ) (z : Q) : cost h m (-z) = cost h m z := by
  refine Fintype.expect_equiv (Equiv.addRight (-z)) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addRight,change,neg_add_cancel_right]
  simp only [eq_comm]

theorem carry {r : ℕ} (hh : 0 < h) (hq : q = r*h) (hm : m ∣ r) (x : Q)
    (hx : coarse h m x ≠ coarse h m (x+(h:Q))) : m ∣ x.val/h+1 := by
  have hu : x.val / h < r := (Nat.div_lt_iff_lt_mul hh).mpr (lt_of_lt_of_eq x.val_lt hq)
  by_contra hn
  have ht : x.val / h + 1 < r := by
    have hn' : x.val / h + 1 ≠ r := fun he ↦ hn (he.symm ▸ hm)
    omega
  have ha : x.val + h < q := by
    apply lt_of_lt_of_eq _ hq.symm
    rw [← Nat.div_lt_iff_lt_mul hh,Nat.add_div_right _ hh]
    exact ht
  have hl : h < q := by omega
  apply hx
  rw [coarse,coarse,ZMod.val_add,ZMod.val_natCast_of_lt hl,Nat.mod_eq_of_lt ha,
    Nat.add_div_right _ hh,Nat.succ_div_of_not_dvd hn]

theorem count_boundary {r : ℕ} (hh : 0 < h) (hq : q = r*h) (hm : m ∣ r) :
    Fintype.card {x : Q // coarse h m x ≠ coarse h m (x+(h:Q))} ≤ h * (r/m) := by
  let S := {x : Q // coarse h m x ≠ coarse h m (x+(h:Q))}
  let t := fun x : S ↦ (x.val.val/h+1)/m
  have he (x : S) : m*t x = x.val.val/h+1 :=
    Nat.mul_div_cancel' (carry hh hq hm x.val x.property)
  have hp (x : S) : 0 < t x := by
    by_contra! h₀
    have ht := he x
    rw [show t x = 0 by omega,mul_zero] at ht
    exact Nat.succ_ne_zero _ ht.symm
  have hb (x : S) : t x ≤ r/m := by
    have hu : x.val.val/h < r := (Nat.div_lt_iff_lt_mul hh).mpr (lt_of_lt_of_eq x.val.val_lt hq)
    exact Nat.div_le_div_right hu
  let f : S → Fin h × Fin (r/m) := fun x ↦
    (⟨x.val.val % h,Nat.mod_lt _ hh⟩,⟨t x-1,by have := hp x; have := hb x; omega⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    have hl : x.val.val % h = y.val.val % h := congrArg (fun p ↦ p.1.val) hxy
    have hu : t x-1 = t y-1 := congrArg (fun p ↦ p.2.val) hxy
    have ht : t x = t y := by have := hp x; have := hp y; omega
    have hd := Nat.succ.inj ((he x).symm.trans ((congrArg (m*·) ht).trans (he y)))
    apply Subtype.ext
    apply ZMod.val_injective
    exact (Nat.mod_add_div _ _).symm.trans (by rw [hl,hd,Nat.mod_add_div])
  simpa only [S,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hf

end

/-! ## A finite bound on the probability of changing upper bits -/

section

variable {q h m : ℕ} [NeZero q]
local notation "Q" => ZMod q

theorem cost_eq (h m : ℕ) (z : Q) :
    cost h m z = (Fintype.card {x : Q // coarse h m x ≠ coarse h m (x+z)}:ℝ) / q := by
  rw [cost,Fintype.expect_eq_sum_div_card,ZMod.card,Fintype.card_subtype,Finset.card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,change,ne_eq,ite_not]

theorem rate {r : ℕ} (hh : 0 < h) (hq : q = r*h) (hm : m ∣ r) :
    cost h m (h:Q) ≤ 1 / (m:ℝ) := by
  have hr : 0 < r := Nat.pos_of_mul_pos_right (hq ▸ NeZero.pos q)
  have hp : 0 < m := Nat.pos_of_dvd_of_pos hm hr
  have hq' : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [cost_eq,div_le_div_iff₀ hq' (by positivity),one_mul]
  have he : h * (r/m) * m = q := by rw [mul_assoc,Nat.div_mul_cancel hm,mul_comm,hq]
  exact_mod_cast (Nat.mul_le_mul_right m (count_boundary hh hq hm)).trans he.le

theorem empty {r : ℕ} (hh : 0 < h) (hq : q = r*h) (hm : r ≤ m) (z : Q) :
    cost h m z = 0 := by
  have he (x : Q) : coarse h m x = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hh).mpr
      (lt_of_lt_of_eq x.val_lt hq)) hm)
  simp [cost,change,he]

theorem powers {w j g : ℕ} (hq : q = 2^w) (hj : j ≤ w)
    (z : Q) (hz : z = 0 ∨ z = (2:Q)^j ∨ z = -((2:Q)^j)) :
    cost (2^j) (2^g) z ≤ (1/2:ℝ)^g := by
  have h : q = 2^(w-j)*2^j := by rw [← pow_add,Nat.sub_add_cancel hj,hq]
  by_cases hg : w-j ≤ g
  · rw [empty (by positivity) h (Nat.pow_le_pow_right (by decide) hg)]
    positivity
  have hd := pow_dvd_pow 2 (le_of_not_ge hg)
  have hb := rate (by positivity) h hd
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hb
  rw [div_pow,one_pow]
  rcases hz with rfl|rfl|rfl
  · rw [unchanged]
    positivity
  · exact hb
  · rwa [opposite]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRedact
