import FormalProof4FHE.LWE.GSWOneCircularStablePairsRate

/-! # Fresh GSW for stable records of pairs or vertices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StablePairs
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open FreeSet (amount)
open PairMarkers (Marks)

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Obs" => HelperEntropy.Observation k
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "sets" => PositiveSet.sets k
local notation "Names" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "readers" => (Fin (dimension k) × Fin (dimension k) → ViewObserver k)
local notation "ListAt" => HelperEntropy.Observation k → Finset (Fin (dimension k) × Fin (dimension k))
local notation "M₂" => amount k * (amount k - 1)

def Light (p : ℝ) (U : Names) :=
  (↑(M₂:ℕ):ℝ) * U.card ≤ (N:ℝ) * ↑(N-1 : ℕ) * p ∨
    ∃ B : Rows, (B.card:ℝ) * m ≤ (N:ℝ) * p ∧
      ∀ e ∈ U, e.1 ≠ e.2 → e.1 ∈ B ∨ e.2 ∈ B

theorem collision (hk : FreeSet.Ready k) {S : ListAt} {D : readers} (hm : Marks k D S)
    {p : ℝ} {y : Obs} (h : Light k p (S y)) : chance k (S y) ≤ p := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  have hn : 1 < N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have : 0 < K^5 := by positivity
    omega
  have hn' : (0:ℝ) < ↑(N-1 : ℕ) := by exact_mod_cast (by omega : 0 < N-1)
  rcases h with h | ⟨B,hb,he⟩
  · exact le_of_mul_le_mul_left ((pair k hm y).trans h) (by positivity)
  have ht : m ≤ N := by
    obtain ⟨A⟩ := ‹Nonempty sets›
    simpa only [PairMarkers.card,Fintype.card_fin] using A.val.card_le_univ
  refine (cover k ht _ B he).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm p]
  exact hb

noncomputable def failures (p : ℝ) (S : ListAt) :=
  𝔼 x, if Light k p (S x) then (0:ℝ) else 1

noncomputable def misses (p : ℝ) (S : ListAt) :=
  𝔼 x, if p < chance k (S x) then (1:ℝ) else 0

theorem exceptional (hk : FreeSet.Ready k) {S : ListAt} {D : readers}
    (hm : Marks k D S) (p : ℝ) : misses k p S ≤ failures k p S := by
  refine Finset.expect_le_expect fun y _ ↦ ?_
  by_cases h : Light k p (S y)
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr (collision k hk hm h))]
  rw [ite_eq_right h]
  split <;> norm_num

noncomputable def cost (P : Polynomial ℕ) :=
  P + ((Polynomial.X+1)^2*(P+2)+1)

theorem enlarged (P : Polynomial ℕ) : P.eval k ≤ (cost P).eval k := by
  rw [cost,Polynomial.eval_add]
  exact Nat.le_add_right _ _

theorem enough (hk : FreeSet.Ready k) (P : Polynomial ℕ) :
    M₂*(P.eval k+2)+1 ≤ (cost P).eval k := by
  have hh : M₂ ≤ K^2 := (PairMarkers.room k hk).2.1.trans
    (Nat.pow_le_pow_left (Nat.log_le_self _ _) _)
  simp only [cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _) (Nat.le_add_left _ _)

def Records (b : ℕ) (p ρ : ℝ) (F : offer) :=
  ∃ (S : ListAt) (D : readers), (∀ e, Mixture wire (D e) b) ∧ Marks k D S ∧
    Preserves k S F ∧ misses k p S ≤ ρ

def BySize (b : ℕ) (p ρ : ℝ) (F : offer) :=
  ∃ (S : ListAt) (D : readers), (∀ e, Mixture wire (D e) b) ∧ Marks k D S ∧
    Preserves k S F ∧ failures k p S ≤ ρ

theorem certified (hk : FreeSet.Ready k) (P : Polynomial ℕ) {p ρ : ℝ} {F : offer}
    (hr : Records k (P.eval k) p ρ F) :
    StableRecords.Certified k (cost P) p ρ F := by
  obtain ⟨S,D,hd,hm,hs,ht⟩ := hr
  choose B hb he using test k hm hd
  refine ⟨B,fun i ↦ TableMoment.grow (hb i) (enough k hk P),stable k hs he,?_⟩
  simp only [StableCharge.rare,StableCharge.rate,he]
  exact ht

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem secure (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    {ρ : ℕ → ℝ} (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p < 1/2) (hc : ∀ᶠ i in atTop, Records i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine StableRecords.secure hl (cost P) F
    (fun i ↦ TableMoment.grow (hf i) (enlarged i P)) hr hp hp' ?_
  filter_upwards [hc,FreeSet.ready] with i hi hk
  exact certified i hk P hi

theorem size_bound (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    {ρ : ℕ → ℝ} (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p < 1/2) (hc : ∀ᶠ i in atTop, BySize i (P.eval i) p (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf hr hp hp' ?_
  filter_upwards [hc,FreeSet.ready] with i hi hk
  obtain ⟨S,D,hd,hm,hs,ht⟩ := hi
  exact ⟨S,D,hd,hm,hs,(exceptional i hk hm p).trans ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StablePairs
