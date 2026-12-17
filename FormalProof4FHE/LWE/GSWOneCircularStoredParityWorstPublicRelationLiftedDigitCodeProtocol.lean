import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelGame

/-! # Interactive evaluation of the two-opening verification bit -/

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

/-- Each bit can depend on the speaker's entire input and earlier transcript.
At a leaf, allow a product of arbitrary local scores. -/
inductive Communicates : ℕ → Panel k → Prop where
  | leaf (d : ℕ) (a : CType → ℝ) (b : Secret k → ℝ) :
      Communicates d (fun C t ↦ a C * b t)
  | matrix {d : ℕ} {J K : Panel k} (p : CType → Bool)
      (x : Communicates d J) (y : Communicates d K) :
      Communicates (d+1) (fun C t ↦ if p C then J C t else K C t)
  | secret {d : ℕ} {J K : Panel k} (p : Secret k → Bool)
      (x : Communicates d J) (y : Communicates d K) :
      Communicates (d+1) (fun C t ↦ if p t then J C t else K C t)

theorem protocol_sum {d : ℕ} {J : Panel k} (h : Communicates k d J) :
    ∃ (a : Fin (2^d) → CType → ℝ) (b : Fin (2^d) → Secret k → ℝ),
      ∀ C t, J C t = ∑ i, a i C * b i t := by
  induction h with
  | leaf d a b =>
    have h : 0 < 2^d := by positivity
    refine ⟨fun i C ↦ if i = ⟨0,h⟩ then a C else 0,fun _ ↦ b,?_⟩
    intro C t
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  | matrix p _ _ hl hr =>
    obtain ⟨a,b,ha⟩ := hl
    obtain ⟨x,y,hx⟩ := hr
    rw [pow_succ,mul_two]
    refine ⟨Fin.append (fun i C ↦ if p C then a i C else 0)
      (fun i C ↦ if p C then 0 else x i C),Fin.append b y,?_⟩
    intro C t
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    cases he : p C <;> simp [ha,hx]
  | secret p _ _ hl hr =>
    obtain ⟨a,b,ha⟩ := hl
    obtain ⟨x,y,hx⟩ := hr
    rw [pow_succ,mul_two]
    refine ⟨Fin.append a x,Fin.append (fun i t ↦ if p t then b i t else 0)
      (fun i t ↦ if p t then 0 else y i t),?_⟩
    intro C t
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    cases he : p t <;> simp [ha,hx]

theorem protocol_rank {d : ℕ} {J : Panel k} (h : Communicates k d J) :
    panelRank k J ≤ 2^d := by
  obtain ⟨a,b,hb⟩ := protocol_sum k h
  let v := fun i ↦ (WithLp.toLp 2 (b i) : SpaceV)
  have hm : panelSpace k J ≤ Submodule.span ℝ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,rfl⟩
    have he : profile k J C = ∑ i, a i C • v i := by
      ext t
      simp [profile,v,hb]
    rw [he]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self i))
  refine (Submodule.finrank_mono hm).trans ?_
  exact (finrank_range_le_card («R» := ℝ) v).trans_eq (Fintype.card_fin _)

theorem communication_small (hl : Hard depth) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (d : ℕ → ℕ)
    (hd : ∀ j, 2^(d j) ≤ P.eval j * 2^(scale j ^ 5))
    (hc : ∀ j u, Communicates j (d j) (checked j (F j) u)) :
    negligible (fun j ↦ ENNReal.ofReal (pairRate j (F j))) := by
  apply pair_small_of_rank hl B P F hf
  intro j u
  refine (protocol_rank j (hc j u)).trans ((hd j).trans_eq ?_)
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  unfold modulus size
  rw [← pow_mul,← pow_add]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
