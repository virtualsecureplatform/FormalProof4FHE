import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixFinder

/-! # From second-secret extraction to ordinary SIS -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)

variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

open IntervalCover.Circuit.Gates.Elimination
open Correction.Affine.Rigidity.Public.Rows (Coords)
open LeftoverHash
variable (T : Columns k → Secret k) (P : Polynomial ℕ)


def secondHit (t : Secret k) : Prop :=
  t ≠ s ∧ syndromeTag k A W t = syndromeTag k A W s ∧ Short k (pairVector k s A t)

theorem hit_of_peer (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q (syndromeTag k Y₀ W) m Y₀ b)
    (t : Secret k) (ht : t ∈ peers k f s C Q (syndromeTag k Y₀ W) Y₀ b)
    (hne : t ≠ s) : secondHit k s Y₀ W t := by
  obtain ⟨htag,hc,_⟩ := peer_facts k f s C Q _ m Y₀ b h t ht
  exact ⟨hne,htag,pair_short k s C H E hk he t hc⟩

theorem secondHit_iff (t : Secret k) :
    secondHit k s A W t ↔ Solves k W (pairVector k s A t) := by
  have hn : pairVector k s A t ≠ 0 ↔ t ≠ s := by
    have hz : pairVector k s A s = 0 := by rw [pairVector,sub_self]
    rw [← hz, (pair_injective k s A).ne_iff]
  unfold secondHit Solves
  rw [hn]
  simp only [syndromeTag,Equiv.apply_eq_iff_eq,pairVector,mulVec_sub,sub_eq_zero]
  tauto

noncomputable def finderRate :=
  expectation ($ᵗ Columns k) fun U ↦ if secondHit k s A U (T U) then (1:ℝ) else 0

theorem finder_eq :
    finderRate k s A T =
      successOn k (fun U ↦ pure (pairVector k s A (T U))) ($ᵗ Columns k) := by
  unfold finderRate successOn
  rw [PartialSearch.event]
  simp only [checkSolution,map_pure,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq,
    secondHit_iff]

theorem finder_secure (hs : UniformSIS) (S : ∀ j, Secret j) (X : ∀ j, Table j)
    (G : ∀ j, Columns j → Secret j) (hg : ∀ j, finderFits j (G j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (finderRate j (S j) (X j) (G j))) := by
  simp_rw [finder_eq]
  exact hs _ ⟨finderCost P + (Polynomial.X+1)^2*(4*(Polynomial.X+1)^2+2),
    fun j U ↦ pairVector j (S j) (X j) (G j U),fun _ ↦ rfl,
    fun j ↦ finder_gates j (S j) (X j) (G j) P (hg j)⟩

/-- The missing computational implication. The finder may use arbitrary fixed
advice and need not produce a successful recovery of the original circuit. -/
def SecondExtraction : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ¬negligible (fun j ↦ ENNReal.ofReal (syndromeRate j (F j) Q)) →
    ∃ (p : Polynomial ℕ) (S : ∀ j, Secret j) (X : ∀ j, Table j)
      (G : ∀ j, Columns j → Secret j),
      (∀ j, finderFits j (G j) (p.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (finderRate j (S j) (X j) (G j)))

theorem sis_failure_of_extraction (hl : Hard size) (he : SecondExtraction Q)
    (hc : ¬Circular) : ¬UniformSIS := by
  rw [circular_iff_syndrome Q hl] at hc
  push Not at hc
  obtain ⟨B,F,hf,hn⟩ := hc
  obtain ⟨p,S,X,G,hg,hr⟩ := he B F hf hn
  exact fun hs ↦ hr (finder_secure p hs S X G hg)

theorem circular_of_second_extraction (hl : Hard depth) (he : SecondExtraction Q) :
    Circular := by
  by_contra hc
  exact sis_failure_of_extraction Q
    (Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
      depth_size Tangent.Clique.Direct.Reorder.Block.fits hl)
    he hc (uniformSIS_of_binary hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
