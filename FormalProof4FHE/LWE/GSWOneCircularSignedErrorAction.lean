import FormalProof4FHE.LWE.GSWOneCircularSignedErrorSampler

/-! # Signing and translating an ordinary binary LWE table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SignedError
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
open FirstMask (draw)
open Sketch (accept)
open TapePrivacy (maskMean)

/-! ## Signing a table and translating it by a public matrix and vector -/

section
variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "Rows" => Bits n
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable (χ : ProbComp (ZMod (modulus k)))
local notation "trial" s:arg => Tangent.Twin.fixed χ n s
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "both" => ProbComp.sampleIID n (symmetric χ)

def columns (r : Rows) (A : As) : As := Matrix.of fun i j ↦ act (r j) (A i j)

theorem inverse (r : Rows) : Function.Involutive (columns (k := k) (d := d) r) := by
  intro A
  ext i j
  exact twice _ _

def masks (r : Rows) : Equiv.Perm (As) := ⟨columns r,columns r,inverse r,inverse r⟩

def change (r : Rows) (X : Tr) : Tr := (columns r X.1, signs r X.2)

theorem inv (r : Rows) : Function.Involutive (change (k := k) (d := d) r) :=
  fun X ↦ Prod.ext (inverse r X.1) (involutive r X.2)

def turn (r : Rows) (U : Tr) : Equiv.Perm (Tr) :=
  (show Equiv.Perm _ from ⟨change r,change r,inv r,inv r⟩).trans (Equiv.addRight U)

theorem apply_draw (r : Rows) (s : Ks) (f : Ys) (A : As) :
    change r (draw s f A) = draw s (signs r f) (columns r A) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simp only [change,draw,Pi.add_apply,vecMul,columns,of_apply,signs]
  cases r j <;> simp [act,dotProduct,add_comm]

theorem uniform (r : Rows) (U : Tr) (F : Test) :
    score ideal (F ∘ turn r U) = score ideal F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (turn r U) _ _ fun _ ↦ rfl

theorem shift (r : Rows) (s : Ks) (U : Tr) (F : Test) (f : Ys) :
    maskMean s f (F ∘ turn r U) =
      maskMean s (signs r f + ProjectedTags.phase s U) F := by
  rw [← TapeAffine.translate]
  refine Fintype.expect_equiv (masks r) _ _ fun A ↦ ?_
  change accept (F (change r (draw s f A) + U)) =
    accept (F (draw s (signs r f) (columns r A) + U))
  rw [apply_draw]

theorem fixed (s : Ks) (F : Test) (U : Tr) :
    (𝔼 r, score (trial s) (F ∘ turn r U)) =
      expectation both fun f ↦ maskMean s (f + ProjectedTags.phase s U) F := by
  rw [sample]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  have h := HintBatches.fixed χ s (0 : Tr) (fun X ↦ accept ((F ∘ turn r U) X))
  simp only [add_zero, show ProjectedTags.phase s (0 : Tr) = 0 by
    simp [ProjectedTags.phase]] at h
  simp only [← shift]
  unfold score
  rw [PartialSearch.event]
  exact h

end

/-! ## Circuit size of signing and translating an auxiliary table -/

section
variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Rows" => Bits n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "trial" s:arg => Tangent.Twin.fixed χ n s
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "both" => ProbComp.sampleIID n (symmetric χ)
local notation "price" => FirstMask.price d n (width k)
local notation "unitCost" => scaleCost (width k) + adder (width k)

theorem word {X : Type} {S' : Signals X} {f : X → R} (hf : Has S' (width k) f 0)
    (b : Bool) (z : R) : Has S' (width k) (fun x ↦ act b (f x) + z) unitCost := by
  have hq : modulus k = 2^(width k) := by unfold modulus; rfl
  cases b
  · exact (plus hq hf (constant z)).budget (by omega)
  exact (plus hq (negate hq hf) (constant z)).budget (by omega)

theorem rows (r : Rows) (U : Tr) : BatchSize S (width k) (turn r U) unitCost := by
  constructor
  · intro i j
    exact word (input.mask i j) (r j) (U.1 i j)
  intro j
  exact word (input.body j) (r j) (U.2 j)

theorem fit (r : Rows) (U : Tr) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (F ∘ turn r U) (price + a) :=
  NativeCoupled.compose _ (bundle (rows r U)) hf

end

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "ideal" => ($ᵗ Table k)
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "both" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (symmetric (narrow (FreeSet.index k)))

theorem build (P : Polynomial ℕ) (r : Rows) (U : Tr) {F : Test} (hf : Mixture S F (P.eval k)) :
    Mixture S (F ∘ turn r U) ((FirstMask.budget P).eval k) := by
  have hp := FirstMask.bound k P
  unfold FirstMask.gates at hp
  exact TableMoment.grow (fit r U hf) (by omega)

theorem finite (P : Polynomial ℕ) {F : Test} (hf : Mixture S F (P.eval k))
    (U : Tr) {δ : ℝ} (hc : cost ((FirstMask.budget P).eval k) δ) :
    (𝔼 s, |(expectation both fun f ↦ maskMean s (f + ProjectedTags.phase s U) F) -
      score ideal F|) ≤ δ := by
  simp only [← fixed]
  have he (s : Ks) : |(𝔼 r, score (trial s) (F ∘ turn r U)) - score ideal F| ≤
      𝔼 r, |score (trial s) (F ∘ turn r U) - score ideal (F ∘ turn r U)| := by
    simp only [uniform]
    conv_lhs =>
      rw [← Finset.expect_const (ι := Rows) Finset.univ_nonempty (score ideal F),
        ← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine (Finset.expect_le_expect (fun s _ ↦ he s)).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_
  simpa using IntervalOrdinary.bound k (fun _ ↦ ()) (fun _ ↦ F ∘ turn r U)
    (fun _ ↦ build k P r U hf) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.SignedError
