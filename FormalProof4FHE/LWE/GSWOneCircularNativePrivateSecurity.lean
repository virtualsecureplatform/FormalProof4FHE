import FormalProof4FHE.LWE.GSWOneCircularNativePrivateLocal

/-! # Security with separate comparisons for different pairs -/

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
open Mini.Remix (atRoot smaller)
variable (k : ℕ)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "idx" => atRoot k

open NativeRows (chosen)
local notation "g₀" => NativeAux.bits k

open NativeLevel (Fit)

/-- A sufficient test using one reference class at a time. -/
theorem secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i, ∃ (I : Finset (Fin (dimension i))) (r : ℕ),
      NativeHints.reserve i ≤ I.card ∧ r ≤ atRoot i ∧ Good i hi (D i) I r) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,he⟩ := NativeBias.transfer hl P
  obtain ⟨α,hα,ha⟩ := comparison_small hl P
  have h₁ := negligible_ofReal_add (negligible_ofReal_add penalty_small hε)
    DiscreteGaussianTail.half_pow_negligible
  have h₂ := scaled rowPolynomial (negligible_ofReal_add h₁ h₁)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h₂
    (negligible_ofReal_add penalty_small hα))
  filter_upwards [he,ha,h,smaller] with i hε' hα' hi hk
  obtain ⟨I,r,hI,hr,hg⟩ := hi hk
  apply ENNReal.ofReal_le_ofReal
  rw [rowPolynomial_eval]
  have hx := total i hk (hε' hk) (D i) (hd i) I hr hg
  rw [two_mul] at hx
  exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp (residual_bound i I (D i))).2)
    (add_le_add hx (add_le_add le_rfl (hα' I hI _ (hd i))))

theorem interactive_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i,
      ∃ (I : Finset (Fin (dimension i))) (a b r : ℕ) (δ : ℝ),
        NativeHints.reserve i ≤ I.card ∧ Interactive i hi I a b (D i) ∧ 0 < r ∧ r ≤ atRoot i ∧
        Fit (2^r) a δ ∧ b+I.card+2^r*(2*NativeAux.bits i+(i+NativeAux.bits i)) ≤ a*I.card) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply secure hl P D hd
  filter_upwards [h] with i hi
  intro hk
  obtain ⟨I,a,b,r,δ,hI,hD,hr,hr',fit,hp⟩ := hi hk
  obtain ⟨π,hπ⟩ := layout_subset i I rfl
  have he : chosen π = I := hπ
  rw [← he] at hD
  refine ⟨I,r,hI,hr',?_⟩
  rw [← he]
  exact single_good i hk π (interactive_single i hk π hD hr fit hp)

open NativeRows (block few_rows)
open NativeMoment (order)
open NativeSparse (price_grows fit block_card)

def limit (i : ℕ) := (NativeSparse.price i - 3) * NativeRows.rows i (order i)

theorem budget_grows (c : ℕ) :
    ∀ᶠ i in atTop, c * NativeRows.rows i (order i) ≤ limit i := by
  filter_upwards [price_grows (c+3)] with i hi
  exact Nat.mul_le_mul_right _ (show c ≤ NativeSparse.price i-3 by omega)

local notation "q₀" => order k
local notation "p₀" => NativeSparse.price k
local notation "u₀" => NativeRows.rows k (order k)
local notation "m₀" => 2^(2*order k)

theorem power_le : 2*q₀ ≤ idx := by
  have ht (j : ℕ) : 2*j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hp := Nat.lt_two_pow_self (n := j)
      omega
  exact (ht q₀).trans (NativeMoment.order_upper k)

theorem reserve_le : NativeHints.reserve k ≤ u₀ := by
  have hp : 0 < g₀ := by
    have : 0 < dimension idx := by have := dimension_ge idx; omega
    unfold NativeAux.bits width scale
    positivity
  have ht : NativeHints.reserve k = g₀+k+1 := rfl
  rw [ht]
  exact (show g₀+k+1 ≤ 2*g₀+k by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem allowed (ha : 3 ≤ p₀) :
    limit k + u₀ + m₀*(2*g₀+(k+g₀)) ≤ p₀*u₀ := by
  have h : m₀*(2*g₀+(k+g₀)) ≤ u₀+u₀ := by
    unfold NativeRows.rows
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold limit
  refine le_trans (Nat.add_le_add_left h _) ?_
  rw [← add_assoc,← Nat.succ_mul,← Nat.succ_mul,← Nat.succ_mul,
    show (p₀-3).succ.succ.succ = p₀ by omega]

/-- Each comparison varies at most one digit in each of a vanishing
fraction of mask rows. Both sides see all the same-key public rows. -/
theorem growing_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ hi, Interactive i hi (block i (order i)) (NativeSparse.price i) (limit i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply interactive_secure hl P D hd
  filter_upwards [h,price_grows 3,few_rows 1] with i hi ha hu
  intro hk
  rw [one_mul] at hu
  refine ⟨_,_,_,_,_,?_,hi hk,Nat.mul_pos (by decide : 0 < 2) (NativeMoment.valid i).1,
    power_le i,fit i (by omega),?_⟩
  · rw [block_card i hu]
    exact reserve_le i
  rw [block_card i hu]
  exact allowed i ha

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
