import FormalProof4FHE.LWE.GSWOneCircularIntervalTriangleSecurity
import FormalProof4FHE.LWE.GSWOneCircularPackedOrdinaryPrefix

/-! # Ordinary binary samples at the small table parameters -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalOrdinary
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (firstCols)
open IntervalTriangle (Table signals)
open NativeSpread (SmallCost)
open Tangent.Twin (fixed)

/-! ## Conditional ordinary binary LWE for a triangular prefix -/

section
variable (k : ℕ)
local notation "M" => count k
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "T" => Nat.choose (aux k) 2
local notation "g" => native k
local notation "L" => span k
local notation "p" => modulus (FreeSet.index k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "key" => Bits (aux k)
local notation "Test" => Table k → ProbComp Bool
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "idealRows" => ($ᵗ Table k)
local notation "big" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) (count k)
local notation "raw" => batch (modulus (FreeSet.index k)) (aux k) (count k) (width (FreeSet.index k))
local notation "large" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (count k) s
local notation "costAt" => NativeSpread.cost (narrow (FreeSet.index k))

theorem length : T ≤ M := by
  refine (Nat.choose_le_choose 2 (Nat.le_succ d)).trans ?_
  exact (Nat.le_add_right _ _).trans (AnchoredHint.room k d (IntervalTriangle.room k))

theorem labeled {L' : Type} [Fintype L'] (z : key → L') (F : L' → big → ProbComp Bool)
    {y : ℕ} (hf : ∀ i, Mixture raw (F i) y)
    {δ : ℝ} (hc : SmallCost p d M w y (narrow J) δ) :
    (𝔼 s, |score (large s) (F (z s)) - score ($ᵗ big) (F (z s))|) ≤ Fintype.card L' * δ := by
  obtain ⟨f,hf',he⟩ := NativeHints.for_labels z F hf (fun _ s ↦ large s) (fun _ _ ↦ $ᵗ big)
  refine he.trans ?_
  simp only [← NativeSpread.cost_binary]
  let g' := fun i s ↦ costAt (f i) (binaryEmbed s)
  refine (Finset.expect_le_expect fun s _ ↦ Finset.single_le_sum
    (f := fun i ↦ g' i s) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (z s))).trans ?_
  rw [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum (fun i _ ↦ hc _ (hf' i))).trans_eq (by simp)

theorem bound {L' : Type} [Fintype L'] (z : key → L') (F : L' → Test)
    {y : ℕ} (hf : ∀ i, Mixture (signals k) (F i) y)
    {δ : ℝ} (hc : SmallCost p d M w y (narrow J) δ) :
    (𝔼 s, |score (trial s) (F (z s)) - score idealRows (F (z s))|) ≤ Fintype.card L' * δ := by
  have ht := labeled k z (fun i ↦ F i ∘ firstCols (length k)) (y := y)
    (fun i ↦ by
      rw [← zero_add y]
      exact NativeCoupled.compose _ (PackedOrdinary.wires (length k)) (hf i)) hc
  simpa only [PackedOrdinary.ordinary,PackedOrdinary.fair] using ht

end

/-! ## A common LWE bound for tables and short labels -/

section
variable (k : ℕ)
local notation "M" => count k
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "key" => Bits (aux k)
local notation "Z" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Test" => Table k → ProbComp Bool
local notation "idealRows" => ($ᵗ Table k)

abbrev Readers := ∀ i, IntervalTriangle.Table i → ProbComp Bool

def ordinary : ProbComp (Table k) := PackedTriangle.source (narrow J) (0 : key → Z)

noncomputable def bias (F : Test) := |score (ordinary k) F - score idealRows F|

theorem finite (F : Test) {y : ℕ} (hf : Mixture (signals k) F y)
    {δ : ℝ} (hc : SmallCost p d M w y (narrow J) δ) : bias k F ≤ δ := by
  rw [bias,ordinary,PackedOrdinary.plain,
    ← Finset.expect_const (ι := key) Finset.univ_nonempty (score idealRows F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa using bound k (fun _ ↦ ()) (fun _ ↦ F) (fun _ ↦ hf) hc

theorem secure (hl : regular) (P : Polynomial ℕ) (F : Readers)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (bias i (F i))) := by
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl P
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (finite i _ (hf i) (hc i))) hd

theorem menu (hl : regular) (P H : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, ∀ (A : Type) [Fintype A], Fintype.card A ≤ H.eval i →
        ∀ (z : Bits (aux i) → A) (F : A → Table i → ProbComp Bool),
          (∀ t, Mixture (signals i) (F t) (P.eval i)) →
          (𝔼 s, |score (fixed (narrow (FreeSet.index i)) (Nat.choose (aux i) 2) s)
            (F (z s)) - score ($ᵗ Table i) (F (z s))|) ≤ ε i := by
  obtain ⟨δ,h₀,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl P
  refine ⟨_,scaled H hd,?_⟩
  intro i A hA ha z F hf
  exact (bound i z F hf (hc i)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (h₀ i))

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalOrdinary
