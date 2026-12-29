import FormalProof4FHE.LWE.GSWOneCircularStableChargeSecurity

/-! # Stable records on the full stored interval key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StableRecords
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (amount)
open UniformCharge (eval raw shift)
open StableCharge (Stable Valid rare)

/-! ## A logarithmic number of differences at any fixed threshold below one half -/

section
variable (c a : ℕ)

def order (k : ℕ) := c * ((a+3) * (span k+1))

theorem length : ∀ᶠ k in atTop, order c a k + 1 ≤ k+1 := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (IntervalBits.band_small 1),
    IntervalBits.log_grows.eventually (eventually_ge_atTop (c*(a+3)+1))] with i hb he
  have hg : c*(a+3)+1 ≤ Nat.log 2 (i+1) :=
    he.trans (Nat.log_mono_right (Nat.le_succ i))
  simp only [IntervalBits.band,pow_one] at hb
  have hh : (c*(a+3)+1)*(span i+1) ≤ i+1 :=
    (Nat.mul_le_mul_right _ (by unfold span; omega : c*(a+3)+1 ≤ span i+1)).trans
      (by rw [← sq]; exact hb)
  rw [Nat.add_mul,one_mul] at hh
  unfold order
  rw [← mul_assoc]
  omega

theorem power (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hc : (2*p)^c ≤ 1/2) :
    4 * (2*p)^(order c a k) ≤ 1/(k+1:ℝ)^(a+1) := by
  have ht : (k+1:ℝ) ≤ 2^(span k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
  have hg : (2:ℝ) ≤ 2^(span k+1) := le_self_pow₀ (by norm_num) (by omega)
  rw [order,pow_mul]
  calc
    _ ≤ 4 * (1/2:ℝ)^((a+3)*(span k+1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (by norm_num)
    _ = 4 / ((2:ℝ)^(span k+1))^(a+3) := by
      rw [one_div,inv_pow,div_eq_mul_inv,← pow_mul,mul_comm (span k+1)]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        show a+3 = (a+1)+2 by omega,pow_add _ (a+1) 2,mul_comm 4]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht _)
        (by nlinarith only [hg]) (by norm_num) (by positivity)

noncomputable def overhead (k : ℕ) (ρ δ : ℝ) :=
  2 * (2*(k+1:ℝ))^(c*(a+3)) * (2*ρ + 3*δ)

theorem price (k : ℕ) {ρ δ : ℝ} (hr : 0 ≤ ρ) (hd : 0 ≤ δ) :
    2^(order c a k + 1) * (2*ρ + 3*δ) ≤ overhead c a k ρ δ := by
  have he : (2:ℝ)^span k ≤ k+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  unfold overhead
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [pow_succ',order,← mul_assoc,mul_comm (c*(a+3)),pow_mul,pow_succ' _ (span k)]
  gcongr

theorem small {ρ δ : ℕ → ℝ} (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (overhead c a i (ρ i) (δ i))) := by
  let X : Polynomial ℕ := 2*(Polynomial.X+1)
  simpa only [overhead,X,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_mul,Polynomial.eval_one,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] using scaled (2*X^(c*(a+3)))
      (negligible_ofReal_add (scaled 2 hr) (scaled 3 hd))

end

/-! ## Fresh GSW from stable records for most uniform inputs -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "L" => span k
local notation "sets" => PositiveSet.sets k
local notation "probes" V:arg => (fun i ↦ UniformCharge.eval k (V i))

def Certified (P : Polynomial ℕ) (p ρ : ℝ) (F : offer) :=
  ∃ B : ↥sets → offer, (∀ j, Mixture wire (B j) (P.eval k)) ∧
    Stable (shift k) (probes B) (eval k F) ∧ rare (probes B) p ≤ ρ

theorem finite (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : SparseSigns.Bound k ((UniformCharge.budget P).eval k) δ)
    {t : ℕ} (hd : t+1 ≤ K) {F : offer} (hf : Mixture wire F (P.eval k))
    {p ρ : ℝ} (hp : 0 ≤ p) (h : Certified k P p ρ F) :
    |score realView F - score fair F| ≤ 4 * (2*p)^t + 2^(t+1) * (2*ρ + 3*δ) := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  obtain ⟨B,hb,hc,hr⟩ := h
  rw [← UniformCharge.original,← UniformCharge.independent]
  have hw : Valid (probes B) := fun j ↦ UniformCharge.unit k (UniformCharge.start k P (hb j))
  exact StableCharge.threshold (shift k) (probes B) (raw k)
    (UniformCharge.extend k P B hb) (UniformCharge.indexed k hd P hk hs
      (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by omega)) hu)
    hw (UniformCharge.start k P hf) hc le_rfl hp hr hδ

theorem priced (P : Polynomial ℕ) (F : offer) (hf : Mixture wire F (P.eval k))
    {p ρ : ℝ} (hp : 0 ≤ p) (h : Certified k P p ρ F) (hk : FreeSet.Ready k) (hs : 4*m ≤ L)
    {δ : ℝ} (hu : SparseSigns.Bound k ((UniformCharge.budget P).eval k) δ)
    {c a : ℕ} (hc : (2*p)^c ≤ 1/2) (ho : order c a k + 1 ≤ K) :
    (adv) F ≤ 1/(k+1:ℝ)^(a+1) +
      (overhead c a k (max ρ 0) (max δ 0) + IntervalTriangle.baseline k F) := by
  change |score realView F - score (GSWOneCircular.zero g N pub µ) F| ≤ _
  have hn : 0 ≤ ρ := (StableCharge.rare_nonneg _ p).trans h.choose_spec.2.2
  have ht := finite k hk hs P (le_max_right _ _) (UniformCharge.monotone k hu) ho hf hp h
  rw [← add_assoc,max_eq_left hn]
  exact (abs_sub_le _ (score fair F) _).trans
    (add_le_add (ht.trans (add_le_add (power c a k hp hc)
      (price c a k hn (le_max_right _ _)))) (abs_sub_comm _ _).le)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1/2)
    (hc : ∀ᶠ i in atTop, Certified i P p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hu⟩ := SparseSigns.uniform hl (UniformCharge.budget P)
  obtain ⟨c,he⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) (show 2*p < 1 by linarith)
  have hn (a : ℕ) := negligible_ofReal_add
    (small c a (ρ := fun i ↦ max (ρ i) 0) (δ := fun i ↦ max (δ i) 0)
      (by simpa using hr) (by simpa using hd)) (IntervalTriangle.zero_private hl P F hf)
  refine UniformCharge.criterion (fun _ ↦ abs_nonneg _) _ ?_ hn ?_
  · intro a i
    unfold overhead IntervalTriangle.baseline
    positivity
  intro a
  filter_upwards [hc,FreeSet.ready,FreeSet.sparsity 4,length c a] with i hh hi hs hx
  exact priced i P (F i) (hf i) hp hh hi hs (hu i) he.le hx

end FormalProof4FHE.LWE.GSWOneCircular.StableRecords
