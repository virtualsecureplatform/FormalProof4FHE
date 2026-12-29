import FormalProof4FHE.LWE.GSWOneCircularEdgeReflectionAction

/-! # Removing bounded mean squared weights from the stored comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EdgeReflection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (correction Readers Efficient)

open SignedError (symmetric)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open UnaryHint (outside)

/-! ## Recovering the unmodified score with bounded mean squared weights -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "ideal" => ($ᵗ Table k)
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "origin" => (fun _ : Fin (aux k) ↦ false)
local notation "zeroes" => (fun _ : Fin (Nat.choose (aux k) 2) ↦ false)
local notation "fixed" s:arg => FirstParity.given (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k) s

variable (U : Finset (Fin (aux k))) (a : Bits (Nat.choose (aux k) 2))
local notation "signsAt" x:arg => ShiftSecret.stars k U a x zeroes

theorem unit (F : Test) (s x : Ks) : |profile k U a F s x| ≤ 1 := by
  have h (X : ProbComp Tr) (G : Test) : score X G ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  obtain ⟨ha,hb⟩ := h (fixed s) (F ∘ reflect k (signsAt x))
  obtain ⟨hc,hd⟩ := h ideal F
  rw [profile,abs_le]
  constructor <;> linarith

noncomputable def correction (F : Test) (c : Ks → Ks → ℝ) :=
  𝔼 s, 𝔼 x, c s x * profile k U a F s x

noncomputable def tail (F : Test) (c : Ks → Ks → ℝ) :=
  |(𝔼 s, profile k U a F s origin) - correction k U a F c|

theorem weighted (F : Test) (c : Ks → Ks → ℝ) {b δ : ℝ}
    (hc : (𝔼 s, 𝔼 x, c s x ^ 2) ≤ b) (he : mass k U a F ≤ δ) :
    |correction k U a F c| ≤ Real.sqrt (b*δ) := by
  let z := profile k U a F
  have ht := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Ks × Ks ↦ c p.1 p.2) (fun p ↦ z p.1 p.2)
  simp only [← Finset.univ_product_univ,Finset.expect_product] at ht
  rw [correction]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine ht.trans (mul_le_mul hc ?_ (by positivity) (le_trans (by positivity) hc))
  refine (Finset.expect_le_expect (fun s _ ↦ Finset.expect_le_expect fun x _ ↦ ?_)).trans he
  rw [← sq_abs,sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit k U a F s x)

theorem compare (F : Test) (c : Ks → Ks → ℝ) {b δ : ℝ}
    (hc : (𝔼 s, 𝔼 x, c s x ^ 2) ≤ b) (he : mass k U a F ≤ δ) :
    |SignedError.error k sym F - tail k U a F c| ≤ Real.sqrt (b*δ) := by
  have h : SignedError.error k sym F = |𝔼 s, profile k U a F s origin| := by
    simp only [SignedError.error,FirstParity.marginal,start,
      Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [h,tail]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  exact weighted k U a F c hc he

end

/-! ## An exact residual comparison for each compiled observer -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)

abbrev Sets := ∀ i, Finset (Fin (aux i))
abbrev Directions := ∀ i, Bits ((aux i).choose 2)
abbrev Weights := ∀ i, Bits (aux i) → Bits (aux i) → ℝ
local notation "Weak" c:arg Q:arg =>
  ∀ᶠ i in atTop, (𝔼 s, 𝔼 x, c i s x ^ 2) ≤ ((Polynomial.eval i Q : ℕ) : ℝ)

def FitsBlock (D : ℕ → ℕ) (U : Sets) :=
  ∀ᶠ i in atTop, ∃ v, ∃ e : Fin (D i) ⊕ Fin v ≃ Fin (aux i), U i = outside i e

theorem all : FitsBlock aux (fun _ ↦ ∅) := by
  refine Eventually.of_forall fun i ↦ ⟨_,BlockLWE.coords (le_refl (aux i)),?_⟩
  exact (Finset.card_eq_zero.mp ((UnaryHint.count_outside _ _).trans (Nat.sub_self _))).symm

def Near (U : Sets) (a : Directions) (c : Weights) (F : Readers) :=
  negligible (fun i ↦ ENNReal.ofReal (tail i (U i) (a i) (F i) (c i)))

theorem negligible_mass {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions)
    (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal (mass i (U i) (a i) (F i))) := by
  obtain ⟨δ,hn,hc⟩ := secure D hl P
  refine negligible_of_eventuallyLE ?_ hn
  filter_upwards [hu] with i hi
  obtain ⟨v,e,he⟩ := hi
  rw [he]
  exact ENNReal.ofReal_le_ofReal (hc i v e _ _ (hf i))

theorem equivalent {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions)
    (Q : Polynomial ℕ) (c : Weights) (hc : Weak c Q)
    (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    SignedError.Near F ↔ Near U a c F := by
  let δ := fun i ↦ mass i (U i) (a i) (F i)
  have hd : negligible (fun i ↦ ENNReal.ofReal (δ i)) := negligible_mass hl hu a P F hf
  have h₀ (i : ℕ) : 0 ≤ δ i := by unfold δ mass; positivity
  have he : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt ((Q.eval i : ℕ) * δ i))) :=
    TableMoment.root (fun _ ↦ Real.sqrt_nonneg _)
      (Eventually.of_forall fun i ↦ (Real.sq_sqrt <|
        mul_nonneg (Nat.cast_nonneg _) (h₀ i)).le) (scaled Q hd)
  refine ActiveSet.negligible_iff he ?_
  filter_upwards [hc] with i hi
  exact compare i _ _ _ _ hi le_rfl

theorem room {D : ℕ → ℕ} {U : Sets} (hu : FitsBlock D U) :
    ∀ᶠ i in atTop, D i ≤ aux i := by
  filter_upwards [hu] with i hi
  obtain ⟨v,e,_⟩ := hi
  have hh : D i + v = aux i := by simpa using Fintype.card_congr e
  omega

theorem compiled {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions)
    (Q : Polynomial ℕ) (c : Weights) (hc : Weak c Q)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near U a c (fun i ↦ IntervalTriangle.observer i (F i)) :=
  (SignedError.compiled (BlockLWE.larger hl (room hu)) P F hf).trans
    (equivalent hl hu a Q c hc (NativeTriangle.budget P) _
      (fun i ↦ IntervalTriangle.efficient i P _ (hf i)))

theorem full_iff {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    {U : Sets} (hu : FitsBlock D U) (a : Directions)
    (Q : Polynomial ℕ) (c : Weights) (hc : Weak c Q) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      Near U a c (fun i ↦ IntervalTriangle.observer i (F i)) :=
  ⟨fun hs P F hf ↦ (compiled hl hu a Q c hc P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl hu a Q c hc P F hf).mpr (hs P F hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.EdgeReflection
