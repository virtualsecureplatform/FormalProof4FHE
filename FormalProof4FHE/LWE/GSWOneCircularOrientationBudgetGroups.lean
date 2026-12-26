import FormalProof4FHE.LWE.GSWOneCircularOrientationBudgetExchange

/-! # Hamming counts for groups chosen by the normalized key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot square_bound)
open NativeWindow (Clean Shared)
open ProjectionSize (Feasible)
open NativeDisclosure (restored)
open NativeLevel (Fit)

/-! ## Encoding the group labels and counts -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "N" => dimension k
local notation "κ" => k+1
local notation "A" => OrientationBudget.price D k

local notation "R" => ratio D k

local notation "w" => bins D k

theorem positive : 0 < w := by unfold bins; positivity

theorem bin_card (hr : 2^16 ≤ R) :
    Fintype.card (Fin N → Fin w × Bool) ≤ 2^((A-3)*N) := by
  have ha := lower k D hr
  have he : 2*w = 2^(A-3) := by
    rw [bins,show A-3 = A-4+1 by omega,pow_succ']
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_bool,mul_comm w,he,← pow_mul]

theorem answer_card (hr : 2^16 ≤ R) :
    Fintype.card (Fin w → Fin (N+1)) ≤ 2^(6*κ^3) := by
  have hl : N+1 ≤ 2^(1+5*κ) := by
    rw [dim_formula,pow_add,mul_comm 5,pow_mul]
    have hn := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := κ)) (by decide : 5 ≠ 0)
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  refine (Nat.pow_le_pow_left hl w).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul (show 1+5*κ ≤ 6*κ by omega) (upper k D hr).2).trans_eq (by ring)

theorem message_cost (hr : 2^16 ≤ R) (hk : 6 ≤ κ) : A * (6*κ^3) + (A-3)*N ≤ (A-2)*N := by
  have h1 := lower k D hr
  have h2 : A*(6*κ^3) ≤ N := by
    rw [dim_formula]
    calc
      _ ≤ 2*κ*(6*κ^3) := Nat.mul_le_mul_right _ (upper k D hr).1
      _ = 2*κ^4*6 := by ring
      _ ≤ 2*κ^4*κ := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  rw [show A-2 = A-3+1 by omega,Nat.succ_mul (A-3) N]
  omega

end

/-! ## An arbitrary test of signed Hamming counts across groups -/

section

variable (k : ℕ) (D : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Poly" => Polynomial ℕ
local notation "κ" => k+1

local notation "R" => ratio D k

local notation "w" => bins D k
local notation "Labels" => Fin (dimension k) → Fin (bins D k) × Bool
local notation "Counts" => Fin (bins D k) → Fin (dimension k+1)
local notation "result" d:arg s:arg W:arg => ENNReal.toReal Pr[= true | d s (save W)]

/-- Each label specifies a group and which value of that bit should count. -/
def tally (L : Labels) (s : Ks) : Counts := fun i ↦
  ⟨(Finset.univ.filter fun t ↦ (L t).1 = i ∧ s t = (L t).2).card,
    Nat.lt_succ_of_le (by
      have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin N)))
        (fun t ↦ (L t).1 = i ∧ s t = (L t).2)
      simpa only [Finset.card_univ,Fintype.card_fin] using h)⟩

/-- The labels can depend on the entire normalized key. Equal counts
must give equal acceptance probability on that key. -/
def Grouped (d : Family) :=
  ∀ W : Obs, Clean k W → ∃ L : Labels, ∀ s t,
    tally k D L s = tally k D L t → result d s W = result d t W

theorem Grouped.menu {d : Family} (hd : Grouped k D d) :
    Menu k (Labels) (Counts) d := by
  have hh : ∀ W : Obs, ∃ L : Labels, Clean k W → ∀ s t,
      tally k D L s = tally k D L t → result d s W = result d t W := by
    intro W
    by_cases hw : Clean k W
    · obtain ⟨L,hL⟩ := hd W hw
      exact ⟨L,fun _ ↦ hL⟩
    exact ⟨fun _ ↦ (⟨0,positive k D⟩,false),fun he ↦ (hw he).elim⟩
  choose L hL using hh
  let inv (r : Labels) := Function.invFun (tally k D r)
  intro V _
  refine ⟨L,tally k D,(fun r i W ↦ result d (inv r i) W),?_,?_⟩
  · intro r i W
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  intro W s hw _
  exact hL W hw _ _ (Function.invFun_eq ⟨s,rfl⟩).symm

theorem Grouped.protocol (hr : 2^16 ≤ R) (hk : 6 ≤ κ) {d : Family} (hd : Grouped k D d) :
    Protocol k D d := by
  let _ : Nonempty (Fin w) := ⟨⟨0,positive k D⟩⟩
  exact (hd.menu k D).protocol k D (bin_card k D hr) (answer_card k D hr) (message_cost k D hr hk)

theorem counters (hs : ∀ i, D i ≤ dimension i) (hl : Hard D)
    (P : Poly) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Grouped i D (restored i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply security D hs hl P d hd
  filter_upwards [h,eventually_ge_atTop (2^20)] with i hi hk
  exact hi.protocol i D (minimum i D (hs _) (hk.trans (Nat.le_succ i))) (by norm_num at hk; omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationBudget
