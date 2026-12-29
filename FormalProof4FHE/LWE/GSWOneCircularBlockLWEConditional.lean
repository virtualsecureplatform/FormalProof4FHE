import FormalProof4FHE.LWE.GSWOneCircularBlockLWELarger

/-! # Affine shifts on the signed table with fixed exterior bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockLWE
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
open FreeSet (aux)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TapePrivacy (maskMean)

open SignedError (turn symmetric)

open Restriction (join)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (firstCols)

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "q" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "χ" => narrow (FreeSet.index k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "ideal" => ($ᵗ Table k)
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "M" => count k
local notation "both" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (symmetric (narrow (FreeSet.index k)))

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits v)
local notation "key" x:arg => Restriction.join e Bool (x,b)
local notation "bill" P:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) u (count k)
  (width (FreeSet.index k)) (Polynomial.eval k (queryPoly P)) (narrow (FreeSet.index k)) δ

theorem initial (P : Polynomial ℕ) {F : Test} (hf : Mixture S F (P.eval k))
    {δ : ℝ} (hc : bill P δ) :
    (𝔼 x, |score (trial (key x)) F - score ideal F|) ≤ δ := by
  have hm := IntervalOrdinary.length k
  have ht : Mixture (batch q d M w) (F ∘ firstCols hm) (P.eval k) := by
    rw [← zero_add (P.eval k)]
    exact NativeCoupled.compose _ (PackedOrdinary.wires hm) hf
  have ha := block χ e (by unfold modulus; rfl) b ht (δ := δ)
    (fun a hg ↦ hc a (hg.budget (overhead k P le_rfl)))
  simpa only [PackedOrdinary.ordinary,PackedOrdinary.fair] using ha

theorem finite (P : Polynomial ℕ) {F : Test} (hf : Mixture S F (P.eval k))
    (U : Tr) {δ : ℝ} (hc : bill (FirstMask.budget P) δ) :
    (𝔼 x, |(expectation both fun f ↦ maskMean (key x)
        (f + ProjectedTags.phase (key x) U) F) - score ideal F|) ≤ δ := by
  simp only [← SignedError.fixed]
  have he (s : Ks) : |(𝔼 r, score (trial s) (F ∘ turn r U)) - score ideal F| ≤
      𝔼 r, |score (trial s) (F ∘ turn r U) - score ideal (F ∘ turn r U)| := by
    simp only [SignedError.uniform]
    conv_lhs =>
      rw [← Finset.expect_const (ι := Rows) Finset.univ_nonempty (score ideal F),
        ← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine (Finset.expect_le_expect (fun x _ ↦ he (key x))).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_
  exact initial k e b (FirstMask.budget P) (SignedError.build k P r U hf) hc

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "ctrl" i:arg a:arg F:arg => Mixture (signals i) F a

theorem family (D : ℕ → ℕ) (hl : OuterLWE.Secure FreeSet.index D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Fin (D i) ⊕ Fin v ≃ Fin (aux i)) (b : Bits v), ∀ F,
      ctrl i (P.eval i) F → ∀ U : Table i,
        (𝔼 x, |(expectation (ProbComp.sampleIID ((aux i).choose 2)
            (symmetric (narrow (FreeSet.index i)))) fun f ↦
          maskMean (join e Bool (x,b)) (f + ProjectedTags.phase (join e Bool (x,b)) U) F) -
          score ($ᵗ Table i) F|) ≤ δ i := by
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost FreeSet.index D hl
    (queryPoly (FirstMask.budget P))
  exact ⟨δ,hn,fun i _ e b _ hf U ↦ finite i e b P hf U (hc i)⟩

theorem fits : ∀ᶠ i in atTop, FixedBlock.left i ≤ aux i := by
  filter_upwards [FreeSet.ready] with i hi
  have hh := hi.2.1
  exact Nat.mul_le_mul_right _ (by omega)

theorem regular_of_left (hl : OuterLWE.Secure FreeSet.index FixedBlock.left) : regular :=
  larger hl fits

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockLWE
