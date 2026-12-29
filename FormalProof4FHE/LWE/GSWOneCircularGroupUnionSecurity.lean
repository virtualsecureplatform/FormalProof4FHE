import FormalProof4FHE.LWE.GSWOneCircularGroupUnionCost

/-! # Security without a common omitted set of groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupUnion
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
open IntervalCover.Circuit.Gates.Decode (unpack)
open FreeSet (aux)
open GroupOffsets (reaction)
open GroupGraph (move HasClique Common)
open UniformCharge (eval)

/-! ## Cancellation at fixed masks, responses and group choices -/

section
variable {E : Type} [DecidableEq E]
local notation "Family" => Finset (Finset E)

theorem average {A : Type} [Fintype A] (S : Family) (f : A → Finset E → ℝ) :
    alternating S (fun G ↦ 𝔼 x, f x G) = 𝔼 x, alternating S (f x) := by
  simp only [alternating,Finset.mul_expect,Finset.expect_sum_comm]

theorem draw {A : Type} [Fintype A] (S : Family) (R : ProbComp A) (f : A → Finset E → ℝ) :
    alternating S (fun G ↦ expectation R (fun x ↦ f x G)) =
      expectation R (fun x ↦ alternating S (f x)) := by
  simp only [alternating,expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun T _ ↦ mul_left_comm _ _ _

theorem centered (S : Family) (hs : S.Nonempty) (f : Finset E → ℝ) (a : ℝ) :
    alternating S (fun G ↦ f G - a) = alternating S f := by
  obtain ⟨V,hv⟩ := hs
  have ht : alternating S (fun _ ↦ a) = 0 := cancel hv (fun _ ↦ rfl)
  rw [← sub_zero (alternating S f),← ht]
  simp only [alternating,mul_sub,Finset.sum_sub_distrib]

end

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Links" => Finset (Fin n × Fin n)
local notation "Family" => Finset (Finset (Fin n × Fin n))
local notation "raw" => UniformCharge.raw k

noncomputable def atInput (F : offer) (e : Grid) (x : All) (X : Obs) (G : Links) :=
  eval k F (X + (0,move k e x G))

noncomputable def onGraph (F : offer) (e : Grid) (G : Links) :=
  𝔼 x, reaction k F (move k e x G)

theorem origin (F : offer) (e : Grid) : onGraph k F e ∅ = reaction k F 0 := by
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  simp only [onGraph,GroupGraph.empty,Finset.expect_const,Finset.univ_nonempty]

theorem store (F : offer) (e : Grid) (x : All) (G : Links) :
    reaction k F (move k e x G) =
      expectation raw (fun X ↦ atInput k F e x X G) - score fair F := by
  rw [reaction,SecretFilter.translated,← UniformCharge.original]
  suffices h : (eval k (NativeShift.shifted k F (0,move k e x G))) =
      (fun X ↦ atInput k F e x X G) by rw [h]
  funext X
  simp only [atInput,eval,NativeShift.shifted,unpack,readView_storeTranscript]

theorem test (F : offer) (e : Grid) {S : Family} (hs : S.Nonempty) :
    alternating S (onGraph k F e) =
      𝔼 x, expectation raw (fun X ↦ alternating S (atInput k F e x X)) := by
  unfold onGraph
  simp_rw [store]
  rw [average S (fun x G ↦ expectation raw
    (fun X ↦ atInput k F e x X G) - score fair F)]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [centered S hs (fun G ↦ expectation raw (fun X ↦ atInput k F e x X G)),
    draw S raw (atInput k F e x)]

end

/-! ## Bounding the remaining interaction of the actual stored observer -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Family" => Finset (Finset (Fin n × Fin n))
local notation "raw" => UniformCharge.raw k

structure Cover (S : Family) (q : ℕ) : Prop where
  some : S.Nonempty
  nonempty : ∅ ∉ S
  groups : ∀ G ∈ S, HasClique k G
  cost : mass S ≤ (q:ℝ)

def Eligible (S : Family) := S.Nonempty ∧ ∅ ∉ S ∧ ∀ G ∈ S, HasClique k G

theorem affordable {S : Family} (hs : Eligible k S) {q : ℕ}
    (hq : 2^S.card ≤ q ∨ 3^(join S).card ≤ q) : Cover k S q := by
  refine ⟨hs.1,hs.2.1,hs.2.2,?_⟩
  rcases hq with hh|hh
  · exact (by_sets S).trans (by exact_mod_cast hh)
  exact (by_union S).trans (by exact_mod_cast hh)

noncomputable def remainder (F : offer) (e : Grid) (S : Family) :=
  𝔼 x, expectation raw (fun X ↦ alternating S (atInput k F e x X))

theorem estimate {b q : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hu : Common k b δ)
    (F : offer) (hf : Mixture wire F b) (e : Grid) {S : Family} (hc : Cover k S q) :
    |reaction k F 0 - remainder k F e S| ≤ (q:ℝ)*δ := by
  rw [remainder,← test k F e hc.some,← origin k F e]
  refine le_trans (closed S hc.nonempty _ hd ?_) (mul_le_mul_of_nonneg_right hc.cost hd)
  rintro G ⟨V,hv,h⟩
  exact (Finset.abs_expect_le _ _).trans
    (GroupGraph.of_common k hu F hf e (GroupGraph.larger k (hc.groups V hv) h))

theorem compare {b q : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hu : Common k b δ)
    (F : offer) (hf : Mixture wire F b) (e : Grid) {S : Family} (hc : Cover k S q) :
    |(adv) F - abs (remainder k F e S)| ≤ IntervalTriangle.baseline k F + (q:ℝ)*δ := by
  have h0 : |(adv) F - abs (reaction k F 0)| ≤ IntervalTriangle.baseline k F := by
    rw [GroupOffsets.base,advantage,score,score]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact le_rfl
  exact (abs_sub_le _ _ _).trans
    (add_le_add h0 ((abs_abs_sub_abs_le _ _).trans (estimate k hd hu F hf e hc)))

theorem zero_of_local (F : offer) (e : Grid) {S : Family}
    (h : ∀ x X, Local S (atInput k F e x X)) : remainder k F e S = 0 := by
  have hv (x : All) (X : Obs) := vanishes S (h x X)
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  simp only [remainder,hv,expectation_const,Finset.expect_const,Finset.univ_nonempty]

end

/-! ## The stored key without a common omitted set -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "I" => Fin (dimension k)
local notation "Jx" => Fin ((2*(k+1)^4))

def Exact (q : ℕ) (F : offer) (a : ℝ) := ∃ (n : ℕ) (e : Fin n × Jx ↪ I)
  (S : Finset (Finset (Fin n × Fin n))),
  Cover k S q ∧ |remainder k F e S| = a

def Decomposes (q : ℕ) (F : offer) := ∃ (n : ℕ) (e : Fin n × Jx ↪ I)
  (S : Finset (Finset (Fin n × Fin n))),
  Cover k S q ∧ ∀ x X, Local S (atInput k F e x X)

end

theorem comparison (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {a : ℕ → ℝ}
    (he : ∀ᶠ i in atTop, Exact i (Q.eval i) (F i) (a i)) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦ ENNReal.ofReal (a i)) := by
  obtain ⟨δ,hd,hu⟩ := GroupGraph.uniform hl P
  refine ActiveSet.negligible_iff (negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf)
    (scaled Q (f := δ) hd)) ?_
  filter_upwards [he,FreeSet.ready] with i hx hi
  obtain ⟨n,e,S,hc,ha⟩ := hx
  rw [← ha]
  exact compare i (hu i).1 ((hu i).2 hi) _ (hf i) e hc

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (h : ∀ᶠ i in atTop, Decomposes i (Q.eval i) (F i)) :
    DigitSlice.Secure noise F := by
  refine (comparison hl P Q F hf (a := fun _ ↦ 0) ?_).mpr
    (by simp only [ENNReal.ofReal_zero]; exact negligible_zero)
  filter_upwards [h] with i hi
  obtain ⟨n,e,S,hc,hh⟩ := hi
  exact ⟨n,e,S,hc,by rw [zero_of_local i _ _ hh,abs_zero]⟩

end FormalProof4FHE.LWE.GSWOneCircular.GroupUnion
