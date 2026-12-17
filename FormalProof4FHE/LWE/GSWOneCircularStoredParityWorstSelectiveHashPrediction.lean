import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectivePinnedSecurity

/-! # A hash-bit game with no secret-dependent affine tag -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



local notation "M" => count k
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (f : Guess k)
variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)



local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "Z" => matrixErrorSampler N M (narrow k)


open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (transformTranscript flip)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable (i : Fin (dimension k)) (c : Bool)

def publicOffset := Affine.Digits.BinaryControls.patch k (fun _ ↦ false)

theorem empty_tag (s : Secret k) : ((incident_affine k ∅).choose s).val = publicOffset k := by
  have hh := Affine.Digits.BinaryControls.card k ∅
  rw [Finset.card_empty,pow_zero] at hh
  refine Finset.card_le_one.mp hh _ ((incident_affine k ∅).choose s).property _ ?_
  apply Finset.mem_image.mpr
  refine ⟨fun _ ↦ false,Finset.mem_univ _,?_⟩
  have he : Affine.Digits.BinaryControls.take k ∅ (fun _ ↦ false) = fun _ ↦ false := by
    funext j
    simp [Affine.Digits.BinaryControls.take]
  rw [he]
  rfl

/-- The assembly procedure accesses only the hash, the fixed coins and the residual batch. -/
noncomputable def fromHash (H : HType) (E : AType) (x : Body k) (C : CType) (z : Fin D → R) (X : Batch k) :=
  let a := publicOffset k
  save (fill k (incident k ∅) (C*H+E - ((Affine.genuine k).1 + a.1))
    ((z ᵥ* H) + (x+a.2)) X)

noncomputable def hashGuess (H : HType) (E : AType) (x : Body k) (C : CType) (z : Fin D → R) (X : Batch k) :=
  predictBit k c C z (f (fromHash k H E x C z X))

def hintBatch (A : AType) (e : Body k) (s : Secret k) :=
  residualView k A e (pinned k i c s)

theorem hint_independent (A : AType) (e : Body k) (s : Secret k) :
    hintBatch k i c A e (switchBit k i s) = hintBatch k i c A e s := by
  rw [hintBatch,hintBatch,pinned_independent]

noncomputable def hashPrediction :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun x ↦
    expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦ expectation ($ᵗ CType) fun C ↦
      expectation blind fun s ↦
        if hashGuess k f c H E x C (binaryEmbed s ᵥ* C) (hintBatch k i c A e s) = s i
        then (1:ℝ) else 0

theorem hash_prediction_eq : hashPrediction k f i c = incidentPrediction k f i c ∅ := by
  unfold hashPrediction incidentPrediction pinnedRate experiment predictionRate
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext x
  apply congrArg (expectation _)
  funext A
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext C
  apply congrArg (expectation _)
  funext s
  unfold attempt decodeAt feed
  simp only [empty_tag k s]
  rfl

theorem circular_iff_hash_prediction (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∀ (l : ∀ j, Fin (dimension j)) (d : Bool),
      negligible (fun j ↦ ENNReal.ofReal (hashPrediction j (F j) (l j) d - 1/2)) := by
  simp_rw [hash_prediction_eq]
  apply circular_iff_prediction (fun _ ↦ ∅) _ hl
  filter_upwards with j
  rw [Finset.card_empty,zero_add]
  exact (Nat.le_succ j).trans (Nat.le_self_pow (by decide) _)


theorem hash_split (s : Secret k) (C : CType) :
    binaryEmbed s ᵥ* C = binaryEmbed (pinned k i false s) ᵥ* C +
      (if s i then C i else 0) := by
  have he : (binaryEmbed s : Fin N → R) =
      binaryEmbed (pinned k i false s) + Pi.single i (if s i then 1 else 0) := by
    funext j
    by_cases hj : j = i
    · subst j
      cases hs : s i <;> simp [pinned,binaryEmbed,hs]
    simp [pinned,binaryEmbed,hj]
  rw [he,add_vecMul,single_vecMul]
  cases s i <;> simp
  rfl

theorem residual_fair (A : AType) (e : Body k) (g : Secret k → Batch k → Bool) :
    (expectation blind fun s ↦ if g (pinned k i false s) (hintBatch k i c A e s) = s i
      then (1:ℝ) else 0) = 1/2 := by
  let q := fun s : Secret k ↦ if g (pinned k i false s) (hintBatch k i c A e s) = s i
    then (1:ℝ) else 0
  have h (s : Secret k) : q (Prediction.toggle i s) = 1 - q s := by
    have ht : Prediction.toggle i s = switchBit k i s := by
      funext j
      by_cases hj : j = i <;> simp [Prediction.toggle,switchBit,hj]
    rw [ht]
    simp only [q,pinned_independent,hint_independent]
    have he : switchBit k i s i = !s i := by simp [switchBit]
    rw [he]
    cases g (pinned k i false s) (hintBatch k i c A e s) <;> cases s i <;> norm_num
  have he := Fintype.expect_equiv (Prediction.toggle i) (fun s ↦ 1-q s) q
    (fun s ↦ (h s).symm)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at he
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  change (𝔼 s, q s) = _
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
