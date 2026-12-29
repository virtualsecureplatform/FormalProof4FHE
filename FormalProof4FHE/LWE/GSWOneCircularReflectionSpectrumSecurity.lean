import FormalProof4FHE.LWE.GSWOneCircularReflectionSpectrumWalsh

/-! # Sparse Walsh representations of the reflected table scores -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReflectionSpectrum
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
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)

open SignedError (symmetric)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open EdgeReflection (Sets Directions FitsBlock profile reflect)

/-! ## Key-dependent sets of Walsh coefficients for the genuine table -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Test" => Table k → ProbComp Bool

variable (U : Finset (Fin (aux k))) (a : Bits (Nat.choose (aux k) 2))
local notation "Menu" => Bits (aux k) → Finset (Bits (aux k))

noncomputable def trace (F : Test) (B : Menu) :=
  |𝔼 s, ∑ r ∈ (B s)ᶜ, coef (profile k U a F s) r|

theorem remainder (F : Test) (B : Menu) :
    EdgeReflection.tail k U a F (fun s ↦ kernel (B s)) = trace k U a F B := by
  unfold EdgeReflection.tail EdgeReflection.correction trace
  rw [← Finset.expect_sub_distrib]
  simp only [subtract]

noncomputable def support (F : Test) (s : Ks) : Finset (Ks) :=
  Finset.univ.filter fun r ↦ coef (profile k U a F s) r ≠ 0

theorem complete (F : Test) (B : Menu) (hb : ∀ s, support k U a F s ⊆ B s) :
    trace k U a F B = 0 := by
  have hz (s : Ks) : ∑ r ∈ (B s)ᶜ, coef (profile k U a F s) r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    by_contra hn
    exact Finset.mem_compl.mp hr (hb s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  simp [trace,hz]

end

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)

abbrev Modes := ∀ i, Bits (aux i) → Finset (Bits (aux i))

def Limited (B : Modes) (Q : Polynomial ℕ) :=
  ∀ᶠ i in atTop, (𝔼 s, ((B i s).card : ℝ)) ≤ (Q.eval i : ℕ)

def Near (U : Sets) (a : Directions) (F : Readers) (B : Modes) :=
  negligible (fun i ↦ ENNReal.ofReal (trace i (U i) (a i) (F i) (B i)))

theorem equivalent {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions) (Q : Polynomial ℕ)
    (B : Modes) (hb : Limited B Q) (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    SignedError.Near F ↔ Near U a F B := by
  have hh := EdgeReflection.equivalent hl hu a Q (fun i s ↦ kernel (B i s))
    (by simpa only [mass] using! hb) P F hf
  simpa only [Near,EdgeReflection.Near,remainder] using! hh

theorem compiled {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions) (Q : Polynomial ℕ)
    (B : Modes) (hb : Limited B Q) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near U a (fun i ↦ IntervalTriangle.observer i (F i)) B :=
  (SignedError.compiled (BlockLWE.larger hl (EdgeReflection.room hu)) P F hf).trans
    (equivalent hl hu a Q B hb (NativeTriangle.budget P) _
      (fun i ↦ IntervalTriangle.efficient i P _ (hf i)))

theorem exact {U : Sets} {a : Directions} {F : Readers} {B : Modes}
    (hc : ∀ᶠ i in atTop, ∀ s, support i (U i) (a i) (F i) s ⊆ B i s) :
    Near U a F B := by
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [hc] with i hi
  simp [complete i _ _ _ _ hi]

theorem sparse {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions) (Q : Polynomial ℕ)
    (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F)
    (hc : Limited (fun i ↦ support i (U i) (a i) (F i)) Q) : SignedError.Near F :=
  (equivalent hl hu a Q _ hc P F hf).mpr (exact (Eventually.of_forall fun _ _ ↦ le_rfl))

theorem stored {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions) (Q : Polynomial ℕ)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hc : Limited (fun i ↦ support i (U i) (a i) (IntervalTriangle.observer i (F i))) Q) :
    DigitSlice.Secure noise F :=
  (compiled hl hu a Q _ hc P F hf).mpr (exact (Eventually.of_forall fun _ _ ↦ le_rfl))

end

/-! ## Testing Walsh support directly on reflected inputs -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "ideal" => ($ᵗ Table k)
local notation "zeroes" => (fun _ : Fin (Nat.choose (aux k) 2) ↦ false)
local notation "fixed" s:arg => FirstParity.given (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k) s

variable (U : Finset (Fin (aux k))) (a : Bits (Nat.choose (aux k) 2))
local notation "signsAt" x:arg => ShiftSecret.stars k U a x zeroes

noncomputable def orbit (F : Test) (Y : Tr) (x : Ks) :=
  Sketch.accept (F (reflect k (signsAt x) Y)) - score ideal F

theorem transfer (F : Test) (s r : Ks) :
    coef (profile k U a F s) r = expectation (fixed s) fun Y ↦ coef (orbit k U a F Y) r := by
  unfold coef
  rw [HiddenVertex.exchange]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [expectation_const_mul]
  unfold orbit
  rw [SquaredBias.expectation_sub,expectation_const]
  simp only [profile,score,PartialSearch.event,Function.comp_apply,Sketch.accept]

def Supported (F : Test) (B : Finset (Ks)) :=
  ∀ Y r, r ∉ B → coef (orbit k U a F Y) r = 0

theorem included {F : Test} {B : Finset (Ks)} (hb : Supported k U a F B) (s : Ks) :
    support k U a F s ⊆ B := by
  intro r hr
  by_contra h
  apply (Finset.mem_filter.mp hr).2
  simp only [transfer,hb _ r h,expectation_const]

theorem mode (r t : Ks) (c : ℝ) (hr : r ≠ t) :
    coef (fun x ↦ (Parity.walsh t x : ℝ) * c) r = 0 := by
  rw [coef,Fintype.expect_eq_sum_div_card]
  simp only [← mul_assoc,← Finset.sum_mul]
  simp only [NativeSpan.walsh_swap r,NativeSpan.walsh_swap t]
  rw [SearchFiber.orthogonal]
  simp [hr]

theorem synth {F : Test} {B : Finset (Ks)} (c : Tr → Ks → ℝ)
    (hc : ∀ Y x, orbit k U a F Y x = ∑ t ∈ B, (Parity.walsh t x : ℝ) * c Y t) :
    Supported k U a F B := by
  intro Y r hr
  simp only [coef,hc,Finset.mul_sum,Finset.expect_sum_comm]
  exact Finset.sum_eq_zero fun t ht ↦ mode k r t (c Y t) (by rintro rfl; exact hr ht)

end

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem pointwise {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions) (P Q : Polynomial ℕ)
    (F : Readers) (hf : Efficient P F)
    (hb : ∀ᶠ i in atTop, ∃ B, Supported i (U i) (a i) (F i) B ∧ B.card ≤ Q.eval i) :
    SignedError.Near F := by
  refine sparse hl hu a Q P F hf ?_
  filter_upwards [hb] with i hi
  obtain ⟨B,hs,hj⟩ := hi
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
    Nat.cast_le.mpr ((Finset.card_le_card (included i _ _ hs s)).trans hj)

end

end FormalProof4FHE.LWE.GSWOneCircular.ReflectionSpectrum
