import FormalProof4FHE.LWE.GSWOneCircularLiftCircuitBound
import FormalProof4FHE.LWE.GSWOneCircularSharedReadsSecurity

/-! # The original public challenge and the independent uniform experiment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftView
open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Finset
open NativeInterior (outside)
open PublicChallenge (levels candidates post)
open Recycle (recycle)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Row" => Fin (dimension k+1)
local notation "PCol" => Fin (publicSamples k)
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "I" => Fin (publicSamples k) → Bool
local notation "Extra" => BatchTranscript R (dimension k) ((dimension k+1) * levels k)
local notation "view" => StoredParity.Circuit.View k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)

/-! ## Public coins and unmodified rows -/

/-- Only public-key columns can be chosen for a fresh encryption. -/
def select (x : I) : Fin M → Bool :=
  Fin.addCases (n := N*C) x (fun _ ↦ false)

theorem injective : Function.Injective (select k) := by
  intro x y h
  funext i
  simpa only [select, Fin.addCases_left] using congrFun h (Fin.castAdd (N*C) i)

def core (Y : Extra) : Core q N C := fun j ↦ Fin.cases (Y.2 j) (fun i ↦ Y.1 i j)

def couple (z X : Obs) (Y : Extra) : Input :=
  (storeTranscript g (X+z), fun bit ↦ ciphertextFromCore g (core k Y) bit)

/-- The translation used to remove selected control rows leaves all
public-key samples in place. -/
def Plain (z : Obs) : Prop :=
  ∀ j : PCol, z.2 (publicColumn g j) = 0 ∧ ∀ i, z.1 i (publicColumn g j) = 0

theorem plain_zero : Plain k 0 := by
  intro j
  exact ⟨rfl, fun _ ↦ rfl⟩

theorem plain_outside (T : Finset (Fin N)) (s : Ks) :
    Plain k (outside k (fun _ ↦ T) s) := by
  intro j
  refine ⟨rfl, fun i ↦ ?_⟩
  open Correction.Worst.PublicRelation.Lifted in
    exact (congrArg Neg.neg (at_public k (fun j ↦
      NativeHints.linear k T (NativeHints.record k T s) j i) j)).trans neg_zero

theorem public_row (z X : Obs) (hz : Plain k z) (j : PCol) (i : Row) :
    tableOfPublicKey (storeTranscript g (n := N) (p := pub) (X+z)).1 j i =
      Fin.cases (X.2 (publicColumn g j)) (fun r ↦ X.1 r (publicColumn g j)) i := by
  simp only [tableOfPublicKey,storeTranscript,publicKeyView_storePublicKey,
    GSWOperations.ciphertextMatrix]
  cases i using Fin.cases
  · exact (congrArg (X.2 (publicColumn g j) + ·) (hz j).1).trans (add_zero _)
  · rename_i a
    exact (congrArg (X.1 a (publicColumn g j) + ·) ((hz j).2 a)).trans (add_zero _)

/-- Reading the challenge columns as a core produces the very same
ciphertexts, with the original selector tape. -/
theorem original (z X : Obs) (hz : Plain k z) (t : Tape) :
    couple k z X (recycle X (select k ∘ t)) =
      candidates k t (storeTranscript g (X+z)) := by
  have he : core k (recycle X (select k ∘ t)) =
      hashCore (tableOfPublicKey (storeTranscript g (n := N) (p := pub) (X+z)).1) t := by
    funext j i
    have h (f : Fin M → R) :
        (∑ h : Fin M, if (select k ∘ t) j h then f h else 0) =
          ∑ h : PCol, if t j h then f (publicColumn g h) else 0 := by
      refine (Fin.sum_univ_add (a := pub) (b := N*C)
        (fun a ↦ if (select k ∘ t) j a then f a else 0)).trans ?_
      simp [Function.comp,select,publicColumn,levels]
    simp only [hashCore, subsetHash, LeftoverHash.binarySubsetSum, Finset.sum_apply,
      ite_apply, Pi.zero_apply, public_row k z X hz]
    cases i using Fin.cases with
    | zero => exact h X.2
    | succ i =>
      change (∑ a : Fin M, if (select k ∘ t) j a then (fun u ↦ X.1 u a) else 0) i = _
      simp only [Finset.sum_apply,ite_apply,Pi.zero_apply]
      exact h (X.1 i)
  simp only [couple,candidates,he]

/-! ## Independent uniform cores give a fair challenge -/

def asCore : Extra ≃ Core q N C where
  toFun := core k
  invFun := fun Y ↦ (Matrix.of fun i j ↦ Y j i.succ, fun j ↦ Y j 0)
  left_inv _ := rfl
  right_inv Y := by
    funext j i
    cases i using Fin.cases <;> rfl

/-- Both possible messages are evaluated on the same ideal core.
Only the selected ciphertext passes to the second stage. -/
def target : ProbComp Input := do
  let X ← $ᵗ Obs
  let Y ← $ᵗ Extra
  pure (couple k 0 X Y)

theorem target_score (F : Input → ProbComp Bool) (z : Obs) :
    (𝔼 X : Obs, 𝔼 Y : Extra, TriangleCenter.yes (F (couple k z X Y))) =
      score (target k) F := by
  unfold score target
  simp only [bind_assoc, LawfulMonad.pure_bind]
  change _ = TriangleCenter.yes (do
    let X ← $ᵗ Obs
    let Y ← $ᵗ Extra
    F (couple k 0 X Y))
  rw [PublicSubset.uniform]
  simp only [PublicSubset.uniform]
  refine Fintype.expect_equiv (Equiv.addRight z) _ _ fun X ↦ ?_
  simp only [couple, Equiv.coe_addRight, add_zero]

theorem fair (A : Attack) : score (target k) (post k A) = 1/2 := by
  rw [← target_score k _ 0]
  refine (expect_congr rfl («g» := fun _ ↦ (1/2:ℝ)) ?_).trans (expect_const univ_nonempty _)
  intro X _
  let V : view := storeTranscript g (X+0)
  let F (Y : Core q N C) :=
    maskingPostprocess g A V.2 (tableOfPublicKey V.1,Y)
  refine (Fintype.expect_equiv (asCore k) _ (fun Y ↦ TriangleCenter.yes (F Y)) ?_).trans ?_
  · intro Y
    simp only [F,maskingPostprocess, storeTable_tableOfPublicKey]
    rfl
  rw [← PublicSubset.uniform, TriangleCenter.yes]
  unfold F
  rw [ideal_fixed_view_probOutput_true g A (tableOfPublicKey V.1) V.2]
  norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftView
