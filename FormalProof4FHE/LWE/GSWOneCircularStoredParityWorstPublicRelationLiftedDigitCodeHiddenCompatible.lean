import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenLoad

/-! # Bounding the probability of a compatible answer uniformly over small finders -/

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

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

noncomputable def compatibleRate (f : Finder k) :=
  hiddenMean k T fun C ↦ if completable k T j C (f C) then 1 else 0

theorem hidden_mono {F G : CType → ℝ} (h : ∀ C, F C ≤ G C) :
    hiddenMean k T F ≤ hiddenMean k T G := by
  apply Span.mono_E
  intro r
  apply Span.mono_E
  exact fun _ ↦ h _

theorem hidden_const (a : ℝ) : hiddenMean k T (fun _ ↦ a) = a := by
  simp only [hiddenMean,expectation_const]

theorem compatible_max (a : ℕ) :
    ∃ (r : V) (f : Finder k), SmallFinder k f a ∧
      ∀ g, SmallFinder k g a → compatibleRate k T j g ≤ partialLaw k T j r f := by
  let Choices := {f : Finder k // SmallFinder k f a}
  let _ : Nonempty Choices := ⟨⟨fun _ _ ↦ false,fun _ ↦ (Builds.constant _ _).budget
    (Nat.zero_le _)⟩⟩
  obtain ⟨⟨r,f⟩,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun z : (Fin N → R) × Choices ↦ partialLaw k T j z.1 z.2.val) Finset.univ_nonempty
  refine ⟨r,f.val,f.property,?_⟩
  intro g hg
  conv_rhs => rw [← expectation_const blanks (partialLaw k T j r f.val)]
  apply Span.mono_E
  exact fun v ↦ h (v,⟨g,hg⟩) (Finset.mem_univ _)

theorem compatible_uniform (hl : Hard shorter) (B : Polynomial ℕ)
    (sets : ∀ i, Finset (Fin (dimension i))) (l : ∀ i, Fin (dimension i))
    (hj : ∀ i, l i ∉ sets i) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (f : Finder i), SmallFinder i f (B.eval i) →
        compatibleRate i (sets i) (l i) f ≤ ε i := by
  choose r f hf he using fun i ↦ compatible_max i (sets i) (l i) (B.eval i)
  exact ⟨_,partial_lwe_secure hl B sets l hj r f hf,he⟩

theorem circular_iff_hidden_load (hl : Hard shorter) (plan : ∀ i, Plan i)
    (sets : ∀ i, Fin (dimension i) → Finset (Fin (dimension i)))
    (hj : ∀ i a, a ∉ sets i a) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (P.eval i)) →
      ∀ l : ∀ i, Fin (dimension i), negligible (fun i ↦ ENNReal.ofReal
        (hiddenLoad i (sets i (l i)) (l i) (plan i) (G i))) := by
  constructor
  · intro h P G hg l
    simp_rw [fun i ↦ hidden_load_eq i _ _ (hj i (l i))]
    exact (circular_iff_lwe_column hl plan (fun i ↦ sets i (l i))).mp h P G hg l
  intro h
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    (fun i ↦ Nat.sub_le _ _) Tangent.Clique.Direct.Reorder.Block.fits hl
  apply (circular_iff_kernel_load hs plan).mpr
  intro P G hg l
  choose f hf he using fun i ↦ column_close i P
  refine negligible_of_le ?_ (negligible_ofReal_add (hl (trialPoly P) f hf) (h P G hg l))
  intro i
  have ht := he i (sets i (l i)) (plan i) (l i) (G i) (hg i)
  rw [abs_sub_comm,← hidden_load_eq i _ _ (hj i (l i))] at ht
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp ht).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
