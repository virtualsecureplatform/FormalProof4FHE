import FormalProof4FHE.LWE.GSWOneCircularNativeBlockMoment
import FormalProof4FHE.LWE.GSWOneCircularNativeHoldDelay

/-! # Installing a hidden subcube in the original batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Restriction (join masks Masks joined)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeNoisy (Fits Efficient slice shift average separated fixed)

variable (k : ℕ) (χ : ProbComp (ZMod (modulus k)))
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "q" => modulus k
local notation "W" => width k

local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "trial" => Tangent.Twin.fixed χ (count k)
variable {d : ℕ} (e : Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k))
local notation "smallBatch" => BatchTranscript (ZMod (modulus k)) d (count k)
local notation "smallGate" => batch (modulus k) d (count k) (width k)
local notation "smaller" => Masks (modulus k) d (count k)
local notation "outside" => Masks (modulus k) (dimension k-d) (count k)
local notation "fair" => ($ᵗ (BatchTranscript (ZMod (modulus k)) d (count k)))

def install (b : Bits (N-d)) (B : outside) (X : smallBatch) : Obs :=
  (masks e (X.1,B),X.2 + binaryEmbed b ᵥ* B)

def pad (b : Bits (N-d)) (F : Check) (X : smallBatch) : ProbComp Bool := do
  let B ← $ᵗ outside
  F (install k e b B X)

theorem pad_size (b : Bits (N-d)) (B : outside) :
    BatchSize smallGate W (install k e b B) (adder W) := by
  have hq : q = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    change Has smallGate W (fun X ↦ Sum.elim X.1 B (e.symm i) j) _
    cases e.symm i with
    | inl u => exact (input.mask u j).budget (Nat.zero_le _)
    | inr u => exact (constant (B u j)).budget (Nat.zero_le _)
  intro j
  exact (plus hq (input.body j) (constant ((binaryEmbed b ᵥ* B) j))).budget (by omega)

theorem pad_gate (b : Bits (N-d)) (F : Check) (P : Polynomial ℕ)
    (hf : Mixture Wires F (P.eval k)) : Mixture smallGate (pad k e b F) ((queryPoly P).eval k) := by
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := IntervalCover.Circuit.randomized
    ($ᵗ outside) (install k e b) F (fun B ↦ bundle (pad_size k e b B)) hf
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hg i).budget (by
    rw [IntervalCover.Circuit.Gates.Decode.query_eval]
    exact Nat.le_succ _),he⟩

theorem split_masks (J : Mask → ℝ) :
    (𝔼 A, J A) = 𝔼 X : smaller, 𝔼 B : outside, J (masks e (X,B)) := by
  have h := Fintype.expect_equiv (masks e : smaller × outside ≃ Mask) (fun p ↦ J (masks e p)) J
    (fun _ ↦ rfl)
  rw [← h,NativePad.avg_prod]

theorem pad_real (b : Bits (N-d)) (a : Bits d) (F : Check) :
    score (trial (join e Bool (a,b))) F = score (trial a) (pad k e b F) := by
  simp only [score,Tangent.Twin.fixed,pad,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [split_masks k e]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  rw [HelperEntropy.exchange]
  simp only [install,joined,add_right_comm (binaryEmbed a ᵥ* X)]

theorem pad_fair (b : Bits (N-d)) (F : Check) :
    score unif F = score fair (pad k e b F) := by
  simp only [score,pad,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [NativePad.avg_prod,NativePad.avg_prod (X := smaller),split_masks k e]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (binaryEmbed b ᵥ* B)) _ _ (fun _ ↦ rfl)

end FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
