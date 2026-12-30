import FormalProof4FHE.LWE.GSWOneCircularVertexPadSecurity

/-! # Padding a uniform binary LWE key with affine dependent bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupedLWE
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

open SingleHint (real)

open Restriction (join masks Masks joined)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)

open BlockLWE (split_masks labeled)

/-! ## Embedding a binary key with affine dependent coordinates -/

section
variable {q d n m l w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q))
variable (e : Fin d ⊕ Fin l ≃ Fin n)
local notation "Obs" => BatchTranscript (ZMod q) n m
local notation "Check" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Wires" => batch q n m w
local notation "smallBatch" => BatchTranscript (ZMod q) d m
local notation "smallGate" => batch q d m w
local notation "outside" => Masks q l m

def Unary (f : Bits d → Bits l) :=
  ∀ j, (∃ b, ∀ x, f x j = b) ∨ ∃ (i : Fin d) (φ : Bool → Bool), ∀ x, f x j = φ (x i)

def Affine (q : ℕ) (f : Bits d → Bits l) :=
  ∃ (K : Masks q d l) (b : Fin l → ZMod q),
    ∀ x, binaryEmbed (f x) = binaryEmbed x ᵥ* K + b

omit [NeZero q] in
theorem scalar {f : Bits d → Bits l} (hf : Unary f) (j : Fin l) :
    ∃ (v : Fin d → ZMod q) (b : ZMod q),
      ∀ x, binaryEmbed (f x) j = binaryEmbed x ⬝ᵥ v + b := by
  let cast (z : Bool) : ZMod q := if z then 1 else 0
  rcases hf j with ⟨b,h⟩|⟨i,φ,h⟩
  · exact ⟨0,cast b,fun x ↦ by simp [binaryEmbed,h,cast]⟩
  refine ⟨Pi.single i (cast (φ true) - cast (φ false)),cast (φ false),fun x ↦ ?_⟩
  rw [dotProduct_single]
  cases he : x i <;> simp [binaryEmbed,h,he,cast]

omit [NeZero q] in
theorem affine {f : Bits d → Bits l} (hf : Unary f) : Affine q f := by
  choose v b h using fun j ↦ scalar (q := q) hf j
  exact ⟨Matrix.of (fun i j ↦ v j i),b,fun x ↦ funext fun j ↦ h j x⟩

def install (K : Masks q d l) (b : Fin l → ZMod q) (B : outside) (X : smallBatch) : Obs :=
  (masks e (X.1 - K * B,B),X.2 + b ᵥ* B)

def reader (K : Masks q d l) (b : Fin l → ZMod q) (F : Check) (X : smallBatch) : ProbComp Bool := do
  let B ← $ᵗ outside
  F (install e K b B X)

omit [NeZero q] in
theorem size (hq : q = 2^w) (K : Masks q d l) (b : Fin l → ZMod q) (B : outside) :
    BatchSize smallGate w (install e K b B) (adder w) := by
  constructor
  · intro i j
    change Has smallGate w (fun X ↦ Sum.elim (X.1 - K * B) B (e.symm i) j) _
    cases e.symm i with
    | inl u =>
      simp only [sub_eq_add_neg]
      exact (plus hq (input.mask u j) (constant (-(K * B) u j))).budget (by omega)
    | inr u => exact (constant (B u j)).budget (Nat.zero_le _)
  intro j
  exact (plus hq (input.body j) (constant ((b ᵥ* B) j))).budget (by omega)

theorem gate (hq : q = 2^w) (K : Masks q d l) (b : Fin l → ZMod q) {F : Check} {a : ℕ}
    (hf : Mixture Wires F a) :
    Mixture smallGate (reader e K b F) ((n+1)*m*w*adder w+a) :=
  IntervalCover.Circuit.randomized ($ᵗ outside) (install e K b) F
    (fun B ↦ bundle (size e hq K b B)) hf

end

/-! ## The transformed mask distribution and the two response laws -/

section
variable {q d n m l w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q))
variable (e : Fin d ⊕ Fin l ≃ Fin n)
local notation "Mask" => Masks q n m
local notation "Check" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "unif" => ($ᵗ (BatchTranscript (ZMod q) n m))
local notation "trial" => Tangent.Twin.fixed η m
local notation "Wires" => batch q n m w
local notation "smaller" => Masks q d m
local notation "outside" => Masks q l m
local notation "fair" => ($ᵗ (BatchTranscript (ZMod q) d m))

variable (K : Masks q d l) (b : Fin l → ZMod q)

theorem shifted (J : Mask → ℝ) :
    (𝔼 A, J A) = 𝔼 X : smaller, 𝔼 B : outside, J (masks e (X - K * B,B)) := by
  rw [split_masks e,Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Equiv.subRight (K * B)) _ _ (fun _ ↦ rfl)

omit [NeZero q] in
theorem dot (a : Bits d) (c : Bits l) (h : binaryEmbed c = binaryEmbed a ᵥ* K + b)
    (X : smaller) (B : outside) :
    binaryEmbed (join e Bool (a,c)) ᵥ* masks e (X-K*B,B) = binaryEmbed a ᵥ* X + b ᵥ* B := by
  rw [joined,h,vecMul_sub,add_vecMul,vecMul_vecMul]
  abel

theorem real (a : Bits d) (c : Bits l) (h : binaryEmbed c = binaryEmbed a ᵥ* K + b)
    (F : Check) :
    score (trial (join e Bool (a,c))) F = score (trial a) (reader e K b F) := by
  simp only [score,Tangent.Twin.fixed,reader,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [shifted e K]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  rw [HelperEntropy.exchange]
  simp only [install,dot e K b a c h,add_right_comm (binaryEmbed a ᵥ* X)]

theorem reference (F : Check) :
    score unif F = score fair (reader e K b F) := by
  simp only [score,reader,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [NativePad.avg_prod,NativePad.avg_prod (X := smaller),shifted e K]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (b ᵥ* B)) _ _ (fun _ ↦ rfl)

theorem block (hq : q = 2^w) {f : Bits d → Bits l} (h : Affine q f)
    {F : Check} {a : ℕ} (hf : Mixture Wires F a) {δ : ℝ}
    (hc : SmallCost q d m w ((n+1)*m*w*adder w+a) η δ) :
    (𝔼 x, |score (trial (join e Bool (x,f x))) F - score unif F|) ≤ δ := by
  obtain ⟨H,v,hv⟩ := h
  simp only [real η e H v _ _ (hv _),reference e H v]
  simpa using labeled η (fun _ ↦ ()) (fun _ ↦ reader e H v F) (fun _ ↦ gate e hq H v hf) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupedLWE
