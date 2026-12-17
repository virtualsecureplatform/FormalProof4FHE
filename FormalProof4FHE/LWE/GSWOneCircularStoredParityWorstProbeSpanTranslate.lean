import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanDetector

/-! # The same response list for every exposed value in the uniform branch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

open Correction.Affine.Digits.Feedback (delta)
open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "AType" => Matrix (Fin N) (Fin M) R

def offset (b : L) : AType :=
  delta k p (known k e b) - delta k p (known k e (origin (N-D)))

theorem delta_split (x : H) (b : L) :
    delta k p (join e Bool (x,b)) =
      offset k e p b + delta k p (join e Bool (x,origin (N-D))) := by
  ext i j
  simp only [delta,offset,Matrix.add_apply,Matrix.sub_apply,of_apply,known]
  cases shape (native k) N (publicSamples k) j with
  | zero => simp [column]
  | linear => simp [column]
  | quadratic u v =>
    cases p j <;> cases hu : e.symm u <;> cases hv : e.symm v <;> simp [column,join,hu,hv]

theorem same_list (X : Batch k) (b : L) :
    response k e p f (save X) b =
      response k e p f (save (X.1 + offset k e p b,X.2)) (origin (N-D)) := by
  funext x
  simp only [response,step,Correction.Affine.Digits.Feedback.query,unpack,readView_storeTranscript,delta_split k e p x b,add_assoc]

noncomputable def reference (X : Batch k) (b : L) :=
  if member (fun i : I ↦ response k e p f (save X) (origin (N-D)) i.val) (known k e b)
    then (1:ℝ) else 0

set_option maxHeartbeats 600000 in
theorem ideal_law :
    idealRate k (detector k e p f d) =
      𝔼 X : Batch k, 𝔼 b : L, reference k e p f d X b := by
  unfold idealRate
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro b _
  let τ : Equiv.Perm (Batch k) :=
    Equiv.prodCongr (Equiv.addRight (offset k e p b)) (Equiv.refl _)
  refine Fintype.expect_equiv τ _ _ ?_
  intro X
  unfold detector reference
  rw [same_list k e p f X b]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
