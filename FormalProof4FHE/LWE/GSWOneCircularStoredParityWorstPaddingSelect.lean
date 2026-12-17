import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingList

/-! # Selecting the unique candidate with ordinary public rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (accepts separated index collisions margin_rows cost_nonneg)

variable {m l : ℕ} (U : Fin m → Pad k) (v : Fin l → Body k)

noncomputable def selectKey (X : Batch k) (b : Fin m → Body k) (H : Batch k) : Secret k :=
  fun o ↦ decide (∃ i j, accepts k X (runList k f U v b H i j) ∧ runList k f U v b H i j o = true)

def solves (B : ℕ) (D : Pad k) :=
  ∀ (s : Secret k) (y : Body k) (b : Fin m → Body k) (H : Batch k),
    accepts k (D,y) s →
    (∀ i, Small k B ((b i - binaryEmbed s ᵥ* U i) + (H.2 - (binaryEmbed s ᵥ* H.1 + signal s)))) →
    selectKey k f U v (D,y) b H = s

theorem solves_of_robust (B : ℕ) (hr : robust k f U v B) (D : Pad k)
    (hd : collisions (index k) (wideRadius k) D < 1) :
    solves k f U v B D := by
  intro s y b H hs he
  obtain ⟨i,hi⟩ := hr s H
  obtain ⟨j,hj⟩ := hi b (he i)
  funext o
  apply Bool.eq_iff_iff.mpr
  rw [selectKey,decide_eq_true_eq]
  constructor
  · rintro ⟨u,w,hu,hw⟩
    have h : s = runList k f U v b H u w := by
      by_contra hn
      exact hd.not_ge (separated k (D,y) s _ hs hu hn)
    exact h.symm ▸ hw
  intro ht
  exact ⟨i,j,by rw [hj]; exact hs,by rw [hj]; exact ht⟩

noncomputable def risk (B m : ℕ) (d : Fin l → Body k) :=
  𝔼 A : Fin m → Pad k, 𝔼 D : Pad k, if solves k f A d B D then (0:ℝ) else 1

theorem risk_bound (hk : 3 ≤ k) (p B : ℕ)
    (hv : ∀ z : Ticket k, ∃ i, admits k f p z (v i)) (n : ℕ) :
    risk k f B n v ≤ failure k f p B n + (1/2:ℝ)^k := by
  apply le_trans _ (add_le_add le_rfl (margin_rows k hk))
  unfold failure risk
  conv_rhs => rhs; rw [← Finset.expect_const
    (Finset.univ_nonempty (α := Fin n → Pad k)) (𝔼 D, collisions (index k) (wideRadius k) D)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  conv_rhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Pad k))
    (if covers k f p B A then (0:ℝ) else 1)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro D _
  have hn : 0 ≤ collisions (index k) (wideRadius k) D := cost_nonneg k (origin N,D,0)
  by_cases ha : covers k f p B A
  · rw [ite_eq_left ha]
    by_cases hd : collisions (index k) (wideRadius k) D < 1
    · rw [ite_eq_left (solves_of_robust k f A v B (robust_of_covers k f A v p B ha hv) D hd)]
      linarith
    split <;> linarith
  rw [ite_eq_right ha]
  split <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
