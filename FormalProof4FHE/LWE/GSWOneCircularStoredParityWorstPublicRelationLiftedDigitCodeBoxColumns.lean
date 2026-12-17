import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxVertices

/-! # Shared bodies and independent column choices across correct answers -/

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

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

open Correction.Affine.Digits.Feedback
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem column_selector (p : Plan k) (bs : Blocks) (s : BitsN)
    (F : (Fin bs.length → Bool) → BitsN) (ha : alignedBox k bs s F)
    (l : Fin M) :
    ∃ u : Option (Fin bs.length), ∀ x : Fin bs.length → Bool, ∀ i,
      delta k p (F x) i l =
        if u.elim false x then delta k p (F (fun _ ↦ true)) i l
        else delta k p (F (fun _ ↦ false)) i l := by
  obtain ⟨i,hi⟩ := one_bit k p 0 0 0 0 0 l
  have he : ∀ s t : BitsN, s i = t i → ∀ a, delta k p s a l = delta k p t a l := by
    intro v w h a
    simpa [matrixInput] using hi v w h a
  by_cases h : ∃ j : Fin bs.length, i ∈ bs.get j
  · obtain ⟨j,hj⟩ := h
    refine ⟨some j,fun x a ↦ ?_⟩
    cases hx : x j <;> simp only [Option.elim,hx,Bool.false_eq_true,ite_false,ite_true] <;>
      exact he _ _ (ha.2.1 j i hj _ _ hx) a
  have hn : ∀ A ∈ bs, i ∉ A := by
    intro A hA
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hA
    exact fun hi ↦ h ⟨j,hi⟩
  exact ⟨none,fun x a ↦ he _ _ ((ha.1 i hn x).trans (ha.1 i hn _).symm) a⟩

theorem rich_record_family (p : Plan k) (f : Guess k) (t d r : ℕ) (bs : Blocks)
    (H : HType) (C : Seed k) (E : AType) (e : Body k) (b : Record k) (s : BitsN)
    (hd : bs.Pairwise Disjoint)
    (h : richBox k r bs (recordAnswers k p f t d H C E e b) s) :
    ∃ (F : (Fin bs.length → Bool) → BitsN) (u : Fin M → Option (Fin bs.length)),
      F (fun _ ↦ false) = s ∧ Function.Injective F ∧ alignedBox k bs s F ∧
      ∀ x, counts k C (F x) = b ∧
        f (save (embedRows k C * H + E + Matrix.of (fun i l ↦
          if (u l).elim false x then delta k p (F (fun _ ↦ true)) i l
          else delta k p s i l),liftRecord k b ᵥ* H + e)) = F x := by
  obtain ⟨F,h0,hF,ha⟩ := box_vertices k r bs _ s hd h
  choose u hu using column_selector k p bs s F ha
  refine ⟨F,u,h0,aligned_injective k _ _ _ ha,ha,fun x ↦ ?_⟩
  obtain ⟨hc,hs,_⟩ := (Finset.mem_filter.mp (hF x)).2
  refine ⟨hc,?_⟩
  have he : delta k p (F x) = Matrix.of (fun i l ↦
      if (u l).elim false x then delta k p (F (fun _ ↦ true)) i l
      else delta k p s i l) := by
    ext i l
    simpa only [Matrix.of_apply,h0] using hu l x i
  simpa only [step,Correction.Affine.Digits.Feedback.query,countView,unpack,readView_storeTranscript,he] using hs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
