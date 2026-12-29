import FormalProof4FHE.LWE.GSWOneCircularStableVerticesParameters

/-! # One-circular security for adaptive records covering a fixed fraction below one half -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StableVertices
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
open Tangent.Clique.Direct.Flip.Original (size)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (amount)
open UniformCharge (eval)
open PairPacking (Meets)
open ExposedGroups (StableAt Records)
open CleanTrials (failures)
open StableRecords (order)

/-! ## Choosing the sampling rate below one half -/

section
variable (c a k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "N" => dimension k
local notation "n" => order (c+1) a k
local notation "u" => (a+3)*(span k+1)

theorem room {p q : ℝ} (hp : p+q < 1) :
    ∀ᶠ i : ℕ in atTop, (i+1:ℝ) ≤ (1 - q - p)*dimension i := by
  obtain ⟨b,hb⟩ := exists_nat_one_div_lt (show 0 < 1-q-p by linarith)
  filter_upwards [eventually_ge_atTop b] with i hi
  have hh : (1:ℝ) ≤ (1-q-p)*(i+1) := by
    refine ((div_lt_iff₀ (by positivity)).mp hb).le.trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hi 1) (by linarith)
  have hg : (i+1:ℝ)^2 ≤ dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos i) (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  calc
    _ ≤ (1-q-p)*(i+1)^2 := by simpa [sq,mul_assoc] using
        mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ i+1 by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by linarith)

theorem choose_rate {p : ℝ} (hp : p < 1/2) :
    ∃ (q : ℝ) (c : ℕ), 0 ≤ q ∧ p+q < 1 ∧ 4 ≤ (2*q)^(c+1) := by
  let q := (1-p+1/2)/2
  have h : 1 < 2*q := by unfold q; linarith
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4:ℝ) h
  exact ⟨q,r,by linarith,by unfold q; linarith,
    hr.le.trans (pow_le_pow_right₀ h.le (Nat.le_succ _))⟩

end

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
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

def Certified (b : ℕ) (p ρ : ℝ) (F : offer) :=
  ∀ n : ℕ, m ≤ n → n ≤ K → ∃ (B : Cover) (D : Dets), Records k D B ∧
    (∀ i, Mixture wire (D i) b) ∧ StableAt k n B F ∧ failures k p B ≤ ρ

theorem priced (P : Polynomial ℕ) (F : offer) (hf : Mixture wire F (P.eval k))
    {p q ρ : ℝ} (h : Certified k (P.eval k) p ρ F) (hk : FreeSet.Ready k)
    (h₁ : 5 ≤ K) (hq : 0 ≤ q) {c a : ℕ} (hc : 4 ≤ (2*q)^(c+1))
    (hh : (k+1:ℝ) ≤ (1-q-p)*N) (hv : (2*order (c+1) a k)^m ≤ K)
    (hs : order (c+1) a k ≤ K)
    {δ : ℝ} (hu : GroupOffsets.Bound k ((enlarged c a P).eval k) δ) :
    (adv) F ≤ 1/(k+1:ℝ)^(a+1) +
      (↑((multiplier c a).eval k)*max δ 0 + max ρ 0 + IntervalTriangle.baseline k F) := by
  change |score realView F - score (GSWOneCircular.zero g N pub µ) F| ≤ _
  have hm := large c a k hk
  obtain ⟨B,D,hb,hd,ht,he⟩ := h _ hm hs
  have hu' : GroupOffsets.Bound k ((enlarged c a P).eval k) (max δ 0) :=
    fun e _ _ hj s tag u z f h' ↦ (hu e hj s tag u z f h').trans (le_max_left _ _)
  have hx := CleanTrials.finite k hu' (le_max_right _ _) hm hs hb hd hf ht
    (circuit c a k P hs) hq (by positivity)
    ((show (↑(order (c+1) a k):ℝ) ≤ k+1 by exact_mod_cast hs).trans hh) (trials c a k hc)
  have hy := hx.trans (price c a k (le_max_right _ _) h₁ hv)
  rw [← add_assoc]
  exact (abs_sub_le _ (score fair F) _).trans (add_le_add
    (hy.trans (add_le_add le_rfl (add_le_add le_rfl (he.trans (le_max_left _ _)))))
    (abs_sub_comm _ _).le)

end

/-! ## Stable records covering any fixed fraction below one half -/

section

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : p < 1/2)
    (h : ∀ᶠ i in atTop, Certified i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨q,c,hq,hh,hc⟩ := choose_rate hp
  choose δ hd hu using fun a ↦ GroupOffsets.uniform hl (enlarged c a P)
  have hn (a : ℕ) := negligible_ofReal_add
    (negligible_ofReal_add
      (scaled (multiplier c a) (f := fun i ↦ max (δ a i) 0) (by simpa using hd a))
      (show negligible (fun i ↦ ENNReal.ofReal (max (ρ i) 0)) by simpa using hr))
    (IntervalTriangle.zero_private hl P F hf)
  refine UniformCharge.criterion (fun _ ↦ abs_nonneg _) _ ?_ hn ?_
  · intro a i
    unfold IntervalTriangle.baseline
    positivity
  intro a
  filter_upwards [h,FreeSet.ready,eventually_ge_atTop 4,room hh,volume c a,
    StableRecords.length (c+1) a] with i hi hk h₁ hs hv ho
  exact priced i P (F i) (hf i) hi hk (by omega) hq hc hs hv (by omega) (hu a i hk)

end

/-! ## Readers of all pair words touching an adaptive set of vertices -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Pair" => Fin (dimension k) × Fin (dimension k)
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

/-- The record and the decision are fixed by the free fields and the
reference words of all ordered pairs incident to the recorded vertices. -/
def Preserves (B : Cover) (F : offer) :=
  ∀ y x, (PairMarkers.stored k).free x = (PairMarkers.stored k).free y →
    (∀ p : Pair, p.1 ∈ B y ∨ p.2 ∈ B y →
      (PairMarkers.stored k).pair x p = (PairMarkers.stored k).pair y p) →
    eval k F x = eval k F y ∧ B x = B y

theorem applicable {B : Cover} {F : offer} (hs : Preserves k B F) (n : ℕ) :
    StableAt k n B F := by
  intro A _ y x he hd
  have hh : y = x + (0,ActiveProducts.correction k A) := by
    rw [he]
    rw [add_assoc]
    simp
  have hf : (PairMarkers.stored k).free y = (PairMarkers.stored k).free x := by
    rw [hh]
    change (x.1 + 0,PairMarkers.residual k (x.2 + ActiveProducts.correction k A)) = _
    rw [add_zero,PairMarkers.identical]
    rfl
  have hw (p : Pair) (hn : ¬ Meets A p) :
      (PairMarkers.stored k).pair y p = (PairMarkers.stored k).pair x p := by
    rw [hh]
    change (x.2 + ActiveProducts.correction k A) (PairMarkers.first k p.1 p.2) = _
    rw [Pi.add_apply,PairMarkers.reference,ite_eq_right hn,add_zero]
    rfl
  have ha (V : Rows) (hv : Disjoint A V) (p : Pair) (hp : p.1 ∈ V ∨ p.2 ∈ V) :
      ¬ Meets A p := by
    rintro ⟨h₁,h₂,_⟩
    exact hp.elim (Finset.disjoint_left.mp hv h₁) (Finset.disjoint_left.mp hv h₂)
  rcases hd with hd|hd
  · obtain ⟨h₁,h₂⟩ := hs x y hf fun p hp ↦ hw p (ha _ hd p hp)
    exact ⟨h₁.symm,h₂.symm⟩
  exact hs y x hf.symm fun p hp ↦ (hw p (ha _ hd p hp)).symm

def BySize (b : ℕ) (p ρ : ℝ) (F : offer) :=
  ∃ (B : Cover) (D : Dets), Records k D B ∧ (∀ i, Mixture wire (D i) b) ∧
    Preserves k B F ∧ failures k p B ≤ ρ

end

/-- With a fixed p below one half, a stable record may expose every
reference word touching up to pN vertices, except on a negligible part
of the uniform distribution. There is no size restriction on real inputs. -/
theorem size_bound (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : p < 1/2)
    (h : ∀ᶠ i in atTop, BySize i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf hr hp ?_
  filter_upwards [h] with i hi
  obtain ⟨B,D,hb,hd,hs,he⟩ := hi
  intro n _ _
  exact ⟨B,D,hb,hd,applicable i hs n,he⟩

end FormalProof4FHE.LWE.GSWOneCircular.StableVertices
