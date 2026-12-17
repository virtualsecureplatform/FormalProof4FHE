import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPeerVector

/-! # Distinct SIS witnesses from simultaneous successful answers -/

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


theorem pair_solves (hk : 11 ≤ k) (he : E ∈ support Z) (t : Secret k)
    (hc : counts k C t = counts k C s) (hne : t ≠ s) :
    Solves k (matrix k J (save (Y₀,y))) (pairVector k s Y₀ t) := by
  refine ⟨?_,pair_short k s C H E hk he t hc,?_⟩
  · intro h
    exact hne (pair_injective k s Y₀ (h.trans (by rw [pairVector,sub_self])))
  rw [pair_eq k s Y₀ t y,mulVec_sub,
    Affine.Rigidity.Public.Rows.Projection.kernel k J _ t,
    Affine.Rigidity.Public.Rows.Projection.kernel k J _ s,sub_self]


theorem many_solutions (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q tag m Y₀ b) :
    ∃ W : Finset (Solution k), m ≤ W.card + 1 ∧
      ∀ v ∈ W, Solves k (matrix k J (save (Y₀,y))) v ∧
        ∃ t ∈ peers k f s C Q tag Y₀ b, v = pairVector k s Y₀ t := by
  let U := (peers k f s C Q tag Y₀ b).erase s
  refine ⟨U.image (pairVector k s Y₀),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (pair_injective k s Y₀)]
    have ht := h.2
    unfold U
    by_cases hs : s ∈ peers k f s C Q tag Y₀ b
    · rw [Finset.card_erase_of_mem hs]
      omega
    rw [Finset.erase_eq_of_notMem hs]
    omega
  intro v hv
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hne,hp⟩ := Finset.mem_erase.mp ht
  exact ⟨pair_solves k s C H E J y hk he t
    (peer_facts k f s C Q tag m Y₀ b h t hp).2.1 hne, t,hp,rfl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
