import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenCompile

/-! # Testing exact recovery on the planted challenge -/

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
local notation "S" => batch (modulus k) (size k - 1) N W
local notation "InCol" => (A0 × (Fin N → R))
local notation "realCol" => LearningWithErrors.distr smallLWE
local notation "randCol" => LearningWithErrors.uniformDistr smallLWE

noncomputable def trialPoly (B : Polynomial ℕ) :=
  Tangent.Clique.Direct.Flip.Original.size * (plantPoly+(feedPoly+B)+1+1)

noncomputable def trialBit (T : Finset (Fin N)) (p : Plan k) (j : Fin N) (t : Secret k)
    (g : MatrixReader k) (r : V) (H : HType) (E : AType) (e : Body k) (x : InCol) :=
  decide (g (matrixInput k p j (plantRow k j t (withheld k T r x)) t H E e) = t)

theorem trial_build (T : Finset (Fin N)) (p : Plan k) (j : Fin N) (t : Secret k)
    (g : MatrixReader k) (r : V) (H : HType) (E : AType) (e : Body k)
    (B : Polynomial ℕ) (hg : Reads k g (B.eval k)) :
    Builds S {trialBit k T p j t g r H E e} ((trialPoly B).eval k) := by
  let F := fun C ↦ g (matrixInput k p j C t H E e)
  let A := plantRow k j t ∘ withheld k T r
  have hw : Builds S (pull A (codeWires k)) (plantPoly.eval k) := by
    have h := (plant_bundle k j t).subst (withheld k T r)
    have hu := (withheld_gates k T r).series h
    unfold pull at hu
    rw [Set.image_image,zero_add] at hu
    exact hu
  have hf (i : Fin N) : Builds S {fun x ↦ F (A x) i}
      (plantPoly.eval k + (feedPoly+B).eval k) := by
    have h := (trial_finder k p j t g H E e B hg i).subst A
    unfold pull at h
    rw [Set.image_singleton] at h
    exact hw.series h
  have he := IntervalCover.Circuit.Gates.Validation.every
    (fun i x ↦ F (A x) i = t i)
    (fun i ↦ combine (hf i) (.constant _ (t i)) (fun u v ↦ decide (u = v)))
  rw [Fintype.card_fin,add_zero] at he
  simp only [trialPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Tangent.Clique.Direct.Flip.Original.size_eq] at he ⊢
  exact he

noncomputable def colAdv (b : InCol → Bool) :=
  |(expectation realCol fun x ↦ if b x then (1:ℝ) else 0) -
    (expectation randCol fun x ↦ if b x then (1:ℝ) else 0)|

theorem col_compile (b : InCol → Bool) {a : ℕ} (hb : Builds S {b} a) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} a ∧
      colAdv k b = Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k f := by
  obtain ⟨f,hf,he⟩ := extendSamples chi (DigitResponse.n_le k) b hb
  refine ⟨f,hf,Eq.trans ?_ he⟩
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    LearningWithErrors.realExperiment,LearningWithErrors.randomExperiment,
    PartialSearch.event,PartialSearch.event]
  have h (x : InCol) : Pr[= true | (pure (b x) : ProbComp Bool)].toReal =
      if b x then (1:ℝ) else 0 := by cases h : b x <;> simp [probOutput_pure]
  simp_rw [h]
  rfl

theorem col_max (a : ℕ) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} a ∧
      ∀ b : InCol → Bool, Builds S {b} a → colAdv k b ≤
        Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k f := by
  let Tests := {b : InCol → Bool // Builds S {b} a}
  let _ : Nonempty Tests := ⟨⟨fun _ ↦ false,(Builds.constant _ _).budget (Nat.zero_le _)⟩⟩
  obtain ⟨b,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun b : Tests ↦ colAdv k b.val) Finset.univ_nonempty
  obtain ⟨f,hf,he⟩ := col_compile k b.val b.property
  exact ⟨f,hf,fun c hc ↦ (h ⟨c,hc⟩ (Finset.mem_univ _)).trans_eq he⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
