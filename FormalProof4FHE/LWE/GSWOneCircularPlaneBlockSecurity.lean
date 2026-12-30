import FormalProof4FHE.LWE.GSWOneCircularPlaneCoverSecurity

/-! # Response comparisons on the high columns of a single block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlaneBlock
open Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open DigitSlice (Observers)
open BitPlane (Varies)
open IntervalCover (noise)
open FreeSet (aux)
open IntervalBits (out Live)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open WalshShatter (Count)
open PrecisionBudget (span)
open WindowBlock (Sound)
open PlaneThreshold (height labels terms)

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Mask" => PlantedMasks.Mask k
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "L" => (span k+1)
local notation "Start" => WindowGap.first k

def Pair (b d : ℕ) (D : offer) (i j : Fin N) :=
  ∀ (r : Level), Start ≤ r.val → ∀ l ∈ Ico r.val W, ∀ A : Masks,
    Varies k (levelRow k (i,j.succ) r) l A → Count (fun y x ↦ out k D (A x,y)) b d

def Local (b d : ℕ) (D : offer) :=
  ∃ T : Choice, Sound k T ∧ ∀ s i j, Live k (T s) s i j → Pair k b d D i j

variable {b d m : ℕ} {D : ViewObserver k}

theorem cover (h : b+10*L*(d+2) ≤ N)
    (hm : Mixture wire D m) (ht : Local k b d D) :
    PlaneCover.Cover k 1 (height k b d) (K^2) 0 D := by
  obtain ⟨T,hs,hp⟩ := ht
  apply PlaneCover.by_tests k hm T hs
  intro s i j hi r hr l hl
  exact PlaneSample.simple k D _ _ (PlaneThreshold.fits k h) (hp s i j hi r hr l hl)

theorem fixed (T : Rows) (ht : aux k ≤ T.card)
    (hp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Pair k b d D i j) : Local k b d D :=
  ⟨fun _ ↦ T,⟨fun _ _ _ ↦ rfl,fun _ ↦ ht⟩,
    fun _ i j hl ↦ hp i hl.1 j hl.2.1 hl.2.2.1⟩

def Exceptions (b d : ℕ) (D : offer) :=
  ∃ E : Finset (Triangle.Index N), FreeSet.Sparse E (aux k) ∧
    ∀ (i j : Fin N) (h : i < j), Triangle.rank i j h ∉ E →
      Pair k b d D i j ∧ Pair k b d D j i

theorem sparse (he : Exceptions k b d D) : Local k b d D := by
  obtain ⟨E,hs,hp⟩ := he
  have hn : 0 < N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    positivity
  have hm : 1*(4*aux k) ≤ N := by
    apply le_of_mul_le_mul_right _ hn
    unfold FreeSet.Sparse at hs
    nlinarith
  have hc := FreeSet.number E hs hm (le_refl (aux k))
  rw [one_pow] at hc
  obtain ⟨T,hT⟩ := card_pos.mp hc
  obtain ⟨_,ht,ha⟩ := (FreeSet.mem_sets E).mp hT
  apply fixed k T ht.ge
  have hh (x y : Fin N) (h : x < y) (hx : x ∈ T) (hy : y ∈ T) :
      Triangle.rank x y h ∉ E := by
    intro hu
    have hl := ha _ hu
    rw [Half.pair_rank] at hl
    exact hl hx hy
  intro i hi j hj h
  rcases lt_or_gt_of_ne h with h | h
  · exact (hp i j h (hh i j h hi hj)).1
  exact (hp j i h (hh j i h hj hi)).2

end

theorem allowed {P : Polynomial ℕ} {D : Observers} {b d : ℕ → ℕ}
    (hs : PlaneThreshold.Slow b d)
    (hf : ∀ᶠ k in atTop, Mixture (wires k) (D k) (P.eval k))
    (hd : ∀ᶠ k in atTop, Local k (b k) (d k) (D k)) : PlaneCover.Allowed D := by
  refine ⟨P,1,_,_,fun _ ↦ 0,WindowGap.square,PlaneThreshold.decay hs,
    by simp only [ENNReal.ofReal_zero]; exact negligible_zero,?_⟩
  filter_upwards [hs 10,hf,hd] with k hk hm hh
  rw [Polynomial.eval_one]
  exact ⟨hm,cover k hk hm hh⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux)
    {P : Polynomial ℕ} {D : Observers} {b d : ℕ → ℕ} (hs : PlaneThreshold.Slow b d)
    (hf : ∀ᶠ k in atTop, Mixture (wires k) (D k) (P.eval k))
    (hd : ∀ᶠ k in atTop, Local k (b k) (d k) (D k)) : DigitSlice.Secure noise D :=
  (PlaneCover.family hl).2 D (allowed hs hf hd)

theorem explicit (hl : OuterLWE.Secure FreeSet.index aux)
    {P : Polynomial ℕ} {D : Observers}
    (hf : ∀ᶠ k in atTop, Mixture (wires k) (D k) (P.eval k))
    (hd : ∀ᶠ k in atTop, Exceptions k (labels k) (terms k) (D k)) :
    Operational.Reusable noise ∧ DigitSlice.Secure noise D := by
  refine ⟨Operational.interval_correct,family hl PlaneThreshold.slow hf ?_⟩
  filter_upwards [hd] with k hk using sparse k hk

end FormalProof4FHE.LWE.GSWOneCircular.PlaneBlock
