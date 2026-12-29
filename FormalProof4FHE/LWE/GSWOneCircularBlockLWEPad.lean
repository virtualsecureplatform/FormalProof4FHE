import FormalProof4FHE.LWE.GSWOneCircularHiddenVertexSecurity

/-! # Ordinary binary LWE with arbitrary known exterior bits -/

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

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (pad)

open Restriction (join masks Masks joined)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)

section
variable {q d n m l w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q))
variable (e : Fin d ⊕ Fin l ≃ Fin n)
local notation "Obs" => BatchTranscript (ZMod q) n m
local notation "Mask" => Masks q n m
local notation "Check" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "unif" => ($ᵗ (BatchTranscript (ZMod q) n m))
local notation "trial" => Tangent.Twin.fixed η m
local notation "Wires" => batch q n m w
local notation "smallBatch" => BatchTranscript (ZMod q) d m
local notation "smallGate" => batch q d m w
local notation "smaller" => Masks q d m
local notation "outside" => Masks q l m
local notation "fair" => ($ᵗ (BatchTranscript (ZMod q) d m))

def install (b : Bits l) (B : outside) (X : smallBatch) : Obs :=
  (masks e (X.1,B),X.2 + binaryEmbed b ᵥ* B)

def pad (b : Bits l) (F : Check) (X : smallBatch) : ProbComp Bool := do
  let B ← $ᵗ outside
  F (install e b B X)

omit [NeZero q] in
theorem pad_size (hq : q = 2^w) (b : Bits l) (B : outside) :
    BatchSize smallGate w (install e b B) (adder w) := by
  constructor
  · intro i j
    change Has smallGate w (fun X ↦ Sum.elim X.1 B (e.symm i) j) _
    cases e.symm i with
    | inl u => exact (input.mask u j).budget (Nat.zero_le _)
    | inr u => exact (constant (B u j)).budget (Nat.zero_le _)
  intro j
  exact (plus hq (input.body j) (constant ((binaryEmbed b ᵥ* B) j))).budget (by omega)

theorem pad_gate (hq : q = 2^w) (b : Bits l) {F : Check} {a : ℕ}
    (hf : Mixture Wires F a) :
    Mixture smallGate (pad e b F) ((n+1)*m*w*adder w+a) :=
  IntervalCover.Circuit.randomized ($ᵗ outside) (install e b) F
    (fun B ↦ bundle (pad_size e hq b B)) hf

theorem split_masks (J : Mask → ℝ) :
    (𝔼 A, J A) = 𝔼 X : smaller, 𝔼 B : outside, J (masks e (X,B)) := by
  have h := Fintype.expect_equiv (masks e : smaller × outside ≃ Mask) (fun p ↦ J (masks e p)) J
    (fun _ ↦ rfl)
  rw [← h,NativePad.avg_prod]

theorem pad_real (b : Bits l) (a : Bits d) (F : Check) :
    score (trial (join e Bool (a,b))) F = score (trial a) (pad e b F) := by
  simp only [score,Tangent.Twin.fixed,pad,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [split_masks e]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  rw [HelperEntropy.exchange]
  simp only [install,joined,add_right_comm (binaryEmbed a ᵥ* X)]

theorem pad_fair (b : Bits l) (F : Check) :
    score unif F = score fair (pad e b F) := by
  simp only [score,pad,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [NativePad.avg_prod,NativePad.avg_prod (X := smaller),split_masks e]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (binaryEmbed b ᵥ* B)) _ _ (fun _ ↦ rfl)

theorem split (J : Bits n → ℝ) :
    (𝔼 s, J s) = 𝔼 b : Bits l, 𝔼 x : Bits d, J (join e Bool (x,b)) := by
  have h := Fintype.expect_equiv (join e Bool)
    (fun p ↦ J (join e Bool p)) J (fun _ ↦ rfl)
  rw [← h,NativePad.avg_prod,Finset.expect_comm]

theorem labeled {L' : Type} [Fintype L'] (z : Bits d → L') (F : L' → smallBatch → ProbComp Bool)
    {y : ℕ} (hf : ∀ i, Mixture smallGate (F i) y)
    {δ : ℝ} (hc : SmallCost q d m w y η δ) :
    (𝔼 s, |score (trial s) (F (z s)) - score ($ᵗ smallBatch) (F (z s))|) ≤ Fintype.card L' * δ := by
  obtain ⟨f,hf',he⟩ := NativeHints.for_labels z F hf (fun _ s ↦ trial s) (fun _ _ ↦ $ᵗ smallBatch)
  refine he.trans ?_
  simp only [← NativeSpread.cost_binary]
  let g' := fun i s ↦ NativeSpread.cost η (f i) (binaryEmbed s)
  refine (Finset.expect_le_expect fun s _ ↦ Finset.single_le_sum
    (f := fun i ↦ g' i s) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (z s))).trans ?_
  rw [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum (fun i _ ↦ hc _ (hf' i))).trans_eq (by simp)

theorem block (hq : q = 2^w) (b : Bits l) {F : Check} {a : ℕ}
    (hf : Mixture Wires F a) {δ : ℝ}
    (hc : SmallCost q d m w ((n+1)*m*w*adder w+a) η δ) :
    (𝔼 x, |score (trial (join e Bool (x,b))) F - score unif F|) ≤ δ := by
  simp only [pad_real η e b,pad_fair e b]
  simpa using labeled η (fun _ ↦ ()) (fun _ ↦ pad e b F) (fun _ ↦ pad_gate e hq b hf) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockLWE
