import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowHard

/-! # Counting the carries across a missing block of upper digit bits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


def windowObs (m : ℕ) : Observation k := fun _ x y ↦
  lower k x = lower k y ∧ x.val / D / m = y.val / D / m

theorem window_regular (m : ℕ) : regularObservation k (windowObs k m) :=
  ⟨fun _ _ ↦ ⟨rfl,rfl⟩,fun _ _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩

theorem window_carry (hd : 1 < D) (hm : m ∣ D) (j : Edge k) (x : T)
    (hx : ¬windowObs k m j x (x + embedDigit k 1)) : m ∣ x.val / D + 1 := by
  have hp : 0 < D := NeZero.pos _
  have hu : x.val / D < D := (Nat.div_lt_iff_lt_mul hp).mpr x.val_lt
  by_contra h
  apply hx
  refine ⟨by rw [map_add,lower_embed,add_zero],?_⟩
  have ht : x.val / D + 1 < D := by
    have hne : x.val / D + 1 ≠ D := fun he ↦ h (he.symm ▸ hm)
    omega
  have ha : x.val + D < D*D :=
    (Nat.div_lt_iff_lt_mul hp).mp (by rw [Nat.add_div_right _ hp]; exact ht)
  rw [ZMod.val_add,embed_val,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hd,mul_one,
    Nat.mod_eq_of_lt ha,Nat.add_div_right _ hp,Nat.succ_div_of_not_dvd h]

theorem carry_count (hd : 1 < D) (hm : m ∣ D) (j : Edge k) :
    Fintype.card {x : T // ¬windowObs k m j x (x + embedDigit k 1)} ≤ D * (D/m) := by
  have hp : 0 < D := NeZero.pos _
  let S := {x : T // ¬windowObs k m j x (x + embedDigit k 1)}
  let q := fun x : S ↦ (x.val.val / D + 1) / m
  have he (x : S) : m * q x = x.val.val / D + 1 :=
    Nat.mul_div_cancel' (window_carry k hd hm j _ x.property)
  have hq (x : S) : 0 < q x := by
    by_contra! h
    have h' := he x
    rw [show q x = 0 by omega,mul_zero] at h'
    exact Nat.succ_ne_zero _ h'.symm
  have hu (x : S) : q x ≤ D/m := by
    have h : x.val.val / D < D := (Nat.div_lt_iff_lt_mul hp).mpr x.val.val_lt
    exact Nat.div_le_div_right h
  let f : S → Fin D × Fin (D/m) := fun x ↦ (⟨x.val.val % D,Nat.mod_lt _ hp⟩,
    ⟨q x - 1,by have := hq x; have := hu x; omega⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hl : x.val.val % D = y.val.val % D := congrArg (fun z ↦ z.1.val) h
    have hh : q x - 1 = q y - 1 := congrArg (fun z ↦ z.2.val) h
    have ht : q x = q y := by have := hq x; have := hq y; omega
    have hd' : x.val.val / D = y.val.val / D := Nat.succ.inj
      ((he x).symm.trans ((congrArg (m * ·) ht).trans (he y)))
    apply Subtype.ext
    apply ZMod.val_injective
    exact (Nat.mod_add_div _ _).symm.trans (by rw [hl,hd',Nat.mod_add_div])
  simpa only [S,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem window_boundary (hd : 1 < D) (hm : m ∣ D) (j : Edge k) :
    boundaryMass k (windowObs k m) j ≤ 1/(m:ℝ) := by
  have hp : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos _)
  have hc := carry_count k hd hm j
  rw [Fintype.card_subtype] at hc
  rw [boundaryMass,Fintype.expect_eq_sum_div_card,ZMod.card]
  have hf (x : T) : flag (¬windowObs k m j x (x + embedDigit k 1)) =
      if ¬windowObs k m j x (x + embedDigit k 1) then (1:ℝ) else 0 := by
    by_cases h : windowObs k m j x (x + embedDigit k 1) <;> simp [flag,h]
  simp_rw [hf]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ht := Nat.mul_le_mul_right m hc
  rw [Nat.mul_assoc,Nat.div_mul_cancel hm] at ht
  exact_mod_cast ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
