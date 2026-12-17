import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenCompatible

/-! # Counting partial answers in exponentially large lists on the real LWE distribution -/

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

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))
local notation "IndexSet" m:arg => ((Fin D → R) × Fin m)

noncomputable def acceptedList {m : ℕ} (L : IndexSet m → Finder k) (C : CType) :=
  Finset.univ.filter fun a ↦ completable k T j C (L a C)

theorem list_mean {m : ℕ} (L : IndexSet m → Finder k) {ε : ℝ}
    (h : ∀ a, compatibleRate k T j (L a) ≤ ε) :
    hiddenMean k T (fun C ↦ ((acceptedList k T j L C).card : ℝ) / Q) ≤ m * ε := by
  let F := fun a C ↦ if completable k T j C (L a C) then (1:ℝ) else 0
  have he (C : CType) : ((acceptedList k T j L C).card : ℝ) / Q =
      (1/Q) * ∑ a, F a C := by
    simp only [F,acceptedList,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
      one_div,inv_mul_eq_div]
  simp_rw [he]
  rw [hidden_factor,hidden_sum k T _ F]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ ↦ h a))
    (by positivity : 0 ≤ 1/Q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul]
  have hq : 0 < Q := by positivity
  exact le_of_eq (by field_simp)

theorem list_covers {m : ℕ} (L : IndexSet m → Finder k) (C : CType)
    (V' : Finset (Secret k)) (a : Secret k → IndexSet m)
    (ha : Set.InjOn a (V' : Set (Secret k)))
    (hv : ∀ t ∈ V', t j = true ∧ imageOf k C t = 0 ∧ agreesOff k T (L (a t) C) t) :
    V'.card ≤ (acceptedList k T j L C).card := by
  apply Finset.card_le_card_of_injOn a _ ha
  exact fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hv t ht⟩

theorem swap_hidden {X : Type} [Fintype X] (P : ProbComp X) (F : CType → X → ℝ) :
    hiddenMean k T (fun C ↦ expectation P (F C)) =
      expectation P (fun x ↦ hiddenMean k T fun C ↦ F C x) := by
  unfold hiddenMean
  rw [swap P blanks (fun x r ↦ expectation (LearningWithErrors.distr smallLWE)
    fun w ↦ F (withheld k T r w) x)]
  apply congrArg (expectation blanks)
  funext r
  exact swap _ _ (fun w x ↦ F (withheld k T r w) x)

theorem hidden_noise_first (p : Plan k) (g : MatrixReader k) :
    hiddenLoad k T j p g =
      expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
        hiddenMean k T (fun C ↦ solvedMass k p j g C H E e) := by
  rw [hidden_count,swap_hidden]
  apply congrArg (expectation _)
  funext H
  rw [swap_hidden]
  apply congrArg (expectation _)
  funext E
  rw [swap_hidden]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
