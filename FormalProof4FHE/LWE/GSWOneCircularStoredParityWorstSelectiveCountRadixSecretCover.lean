import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixStablePart

/-! # Body certificates on secret-dependent blocks of the original key -/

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

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

variable (J : Secret k → Finset (Secret k))
variable (Q : Polynomial ℕ)
variable (U : Secret k → Groups (dimension k))
variable (a : ℕ)
open GSWQuadraticPreimageGSW
open Fragile (pairAt certifies)
local notation "g" => native k
local notation "PP" => publicSamples k
variable (A : Table k) (e : Body k)


theorem skew_origin :
    Tangent.Clique.Direct.signal g PP s ∅ = sig s := by
  have hz : (Tangent.Clique.offset s ∅ : Fin N → R) = 0 := by
    ext
    simp [Tangent.Clique.offset]
  have hc : Layout.cross g N PP (0 : Fin N → R) = 0 := by
    funext j
    unfold Layout.cross
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl
  unfold signal Tangent.Clique.Direct.signal
  rw [Layout.signal_eq,hz,hc,sub_zero]

theorem skew_support (T : Groups N) (j : Fin M)
    (h : Tangent.Clique.Direct.signal g PP s T j ≠ sig s j) :
    pairAt k j ≠ ∅ ∧ pairAt k j ⊆ T := by
  rw [← skew_origin] at h
  revert h
  refine Fin.addCases (m := PP) (n := columns g N) (fun i ↦ ?_) (fun c ↦ ?_) j
  · simp [Tangent.Clique.Direct.public_zero]
  intro h
  cases hc : (fullLayout g N).coordinate c with
  | none => exact (h (Tangent.Clique.Direct.unchanged g PP s T c (Or.inl hc))).elim
  | some v =>
    by_cases hj : v = encryptedIndex g c
    · exact (h (Tangent.Clique.Direct.unchanged g PP s T c (Or.inr (hj ▸ hc)))).elim
    have ht : encryptedIndex g c ∈ T ∧ v ∈ T := by
      by_contra hn
      exact h (sub_eq_zero.mp ((Tangent.Clique.Direct.pair_shift g PP s T c v hc hj).trans
        (ite_eq_right hn)))
    simp [pairAt,hc,hj]
    exact Finset.insert_subset ht.2 (Finset.singleton_subset_iff.mpr ht.1)

def sparseCertificate : Prop :=
  ∃ (L : Finset (Fin M)) (B : Groups N),
    certifies k f d (A,actual k s A e) L ∧ 2^B.card ≤ Q.eval k ∧
    ∀ j ∈ L, pairAt k j ≠ ∅ → pairAt k j ⊆ U s → ∃ i ∈ pairAt k j, i ∈ B

theorem sparse_stable (ha : distance k (onActual k f s A e) s ≤ a)
    (h : sparseCertificate k f s d Q U A e) : stablePart k f s d Q U a A e := by
  obtain ⟨L,B,hc,hb,hcover⟩ := h
  refine ⟨ha,U s \ B,Finset.sdiff_subset,?_,?_⟩
  · refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hb
    have hh : (U s).card ≤ (U s \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    omega
  intro T ht
  rw [skew_eq]
  apply hc (A,binaryEmbed s ᵥ* A + e + Tangent.Clique.Direct.signal g PP s T) rfl
  intro j hj
  have hsame : Tangent.Clique.Direct.signal g PP s T j = sig s j := by
    by_contra hn
    obtain ⟨hne,hsub⟩ := skew_support k s T j hn
    obtain ⟨i,hi,hi'⟩ := hcover j hj hne (hsub.trans (ht.trans Finset.sdiff_subset))
    exact (Finset.mem_sdiff.mp (ht (hsub hi))).2 hi'
  simp only [actual,Pi.add_apply,hsame]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
