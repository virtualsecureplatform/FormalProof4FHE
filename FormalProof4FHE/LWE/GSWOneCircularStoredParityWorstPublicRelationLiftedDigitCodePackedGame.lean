import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedMiss

/-! # Distributional detection of successful compressed inputs -/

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

open FormalProof4FHE.BlockBinary

theorem missed_iff (hl : Hard size) (P B : Polynomial ℕ)
    (F : ∀ j, Guess j) (d : ∀ j, View j → Bool)
    (hf : ∀ j, Fits j (F j) (P.eval j))
    (hd : ∀ j, Builds (Circuit.wires j) {d j} (B.eval j))
    (hu : negligible (fun j ↦ ENNReal.ofReal (uniformAccept j (d j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (missed j (F j) (d j))) := by
  have ht := fixed_transfer hl P F hf
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add ht h)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact (missed_le j _ _).trans (sub_le_iff_le_add.mp (le_abs_self _))
  intro hm
  refine negligible_of_le ?_ (negligible_ofReal_add ht
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      (negligible_ofReal_add (negligible_ofReal_add (base_uniform hl B d hd) hu) hm)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl ?_)
  exact (missed_upper j _ _).trans (add_le_add le_rfl
    (add_le_add (sub_le_iff_le_add.mp (le_abs_self _)) le_rfl))

theorem circular_iff_missed (hl : Hard size) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∃ (B : Polynomial ℕ) (d : ∀ j, View j → Bool),
        (∀ j, Builds (Circuit.wires j) {d j} (B.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (uniformAccept j (d j))) ∧
        negligible (fun j ↦ ENNReal.ofReal (missed j (F j) (d j))) := by
  rw [StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
      (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)]
  constructor
  · intro h P F hf
    let d := fun j (_ : View j) ↦ false
    have hd (j : ℕ) : Builds (Circuit.wires j) {d j} ((0 : Polynomial ℕ).eval j) := by
      rw [Polynomial.eval_zero]
      exact .constant _ false
    have hu : negligible (fun j ↦ ENNReal.ofReal (uniformAccept j (d j))) := by
      simp [uniformAccept,d]
      exact negligible_zero
    exact ⟨0,d,hd,hu,(missed_iff hl P 0 F d hf hd hu).mp (h P F hf)⟩
  intro h P F hf
  obtain ⟨B,d,hd,hu,hm⟩ := h P F hf
  exact (missed_iff hl P B F d hf hd hu).mpr hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
