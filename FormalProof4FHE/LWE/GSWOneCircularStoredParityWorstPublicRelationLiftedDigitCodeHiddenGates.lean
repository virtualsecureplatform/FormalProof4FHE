import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTest

/-! # Circuits for checking partial answers -/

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

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k)) (r : Fin (dimension k) → ZMod (modulus k)) (f : Finder k)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open IntervalCover.Circuit.Gates.Validation (interval select)
local notation "S" => batch (modulus k) (size k - 1) N W

theorem withheld_gates : Builds S (pull (withheld k T r) (codeWires k)) 0 := by
  have h (t : Fin N × Fin D) :
      Has S W (fun x ↦ withheld k T r x t.1 t.2) 0 := by
    obtain ⟨i,l⟩ := t
    obtain ⟨a,rfl⟩ := (columnOrder k).surjective l
    cases a with
    | none =>
      simp only [withheld,assembled_head,disclose]
      by_cases hi : i ∈ T
      · simp only [hi,ite_true]; exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.body i
      simp only [hi,ite_false]; exact constant _
    | some a =>
      simp only [withheld,assembled_tail]
      exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.mask a i
  have hc := collect h
  rw [Nat.mul_zero] at hc
  refine (hc.series (Builds.wires ?_)).budget (by decide)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact Or.inr ⟨t,rfl⟩

theorem gap_entry (i : Fin N) :
    Has S W (fun x ↦ (x.2 - disclose k T r x.2) i) (adder W) := by
  simp only [Pi.sub_apply,disclose]
  by_cases hi : i ∈ T
  · simp only [hi,ite_true,sub_self]
    exact (constant _).budget (Nat.zero_le _)
  simp only [hi,ite_false,sub_eq_add_neg]
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hb : Has S W (fun x ↦ x.2 i) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.body i
  simpa only [zero_add] using plus hq hb (constant (-r i))

def gapCost (m w a : ℕ) :=
  a + window w (m * (w * (a + adder w + 1) + adder w)) + 1

set_option maxHeartbeats 650000 in
theorem check_gates {a : ℕ} (hf : SmallFinder k f a) :
    Builds S {checkGap k T j r f} (gapCost N W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hy (i : Fin N) : Builds S {fun x ↦ f (withheld k T r x) i} a := by
    have h := (hf i).subst (withheld k T r)
    unfold pull at h
    rw [Set.image_singleton] at h
    exact ((withheld_gates k T r).series h).budget (by omega)
  have h := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ select (hy i) (gap_entry k T r i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  have ht := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine (hy j)
    (interval hq h (N * narrowPrecision k)) (· && ·)
  convert ht using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [checkGap,Dual.mag,dotProduct,binaryEmbed,mul_ite]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
