import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedFew

/-! # Discarding exceptional successful inputs on the original fresh distribution -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable (I : Positions k) (f : Guess k) (d : View k → Bool)

def gatedGuess : Guess k := fun v i ↦ d v && f v i

theorem gated_small (P B : Polynomial ℕ) (hf : Fits k f (P.eval k))
    (hd : Builds (Circuit.wires k) {d} (B.eval k)) :
    Fits k (gatedGuess k f d) ((B + P + 1).eval k) := by
  intro i
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact combine hd (hf i) (· && ·)

noncomputable def keptCorrect (x : Batch k) :=
  Finset.univ.filter fun y : Secret k ↦ ∃ A : AType,
    (∀ a l, ¬internalEntry k I a l → A a l = x.1 a l) ∧
      (A,x.2) ∈ support (freshKey y) ∧ d (save (A,x.2)) = true ∧ f (save (A,x.2)) = y

def sparseGate : Prop := ∀ x : Batch k, (keptCorrect k I f d x).card < 2^k

theorem gate_few (h : sparseGate k I f d) : fewCorrect k I (gatedGuess k f d) := by
  intro x
  have hs : correctOn k I (gatedGuess k f d) x ⊆ insert (fun _ ↦ false) (keptCorrect k I f d x) := by
    intro y hy
    obtain ⟨_,A,ha,hx,rfl⟩ := Finset.mem_filter.mp hy
    cases he : d (save (A,x.2)) with
    | false =>
      apply Finset.mem_insert.mpr
      left
      funext i
      simp [gatedGuess,he]
    | true =>
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,A,ha,hx,he,?_⟩)
      funext i
      simp [gatedGuess,he]
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (h x))

noncomputable def rejectedWins :=
  expectation (source k) fun x ↦
    if d (save (x.2 + actual k x)) then 0 else reward k f x (actual k x)

theorem rejected_le (F : ∀ j, Guess j) :
    rejectedWins k (F k) d ≤ wins k (F k) := by
  rw [Correction.diagonal F k]
  apply Span.mono_E
  intro x
  split
  · unfold reward
    split <;> norm_num
  exact le_rfl

theorem gated_upper (F : ∀ j, Guess j) (g : ∀ j, View j → Bool) :
    wins k (F k) ≤ rejectedWins k (F k) (g k) + wins k (gatedGuess k (F k) (g k)) := by
  rw [Correction.diagonal F k,Correction.diagonal (fun j ↦ gatedGuess j (F j) (g j)) k,
    rejectedWins,← expectation_add]
  apply Span.mono_E
  intro x
  split
  next he =>
    have hh : gatedGuess k (F k) (g k) (save (x.2 + actual k x)) =
        F k (save (x.2 + actual k x)) := by
      funext i
      simp [gatedGuess,he]
    simp only [reward,hh,zero_add,le_refl]
  apply le_add_of_nonneg_right
  unfold reward
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
