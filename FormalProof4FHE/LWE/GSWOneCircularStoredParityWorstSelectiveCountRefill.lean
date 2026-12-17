import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountEntries

/-! # Recovery after refilling a few entries of each residual mask -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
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
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical



open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWMixedStoredView
local notation "read" => unpack (native k) (publicSamples k)

abbrev Keep (j : ℕ) := Fin (count j) → Fin (dimension j - j) → Fin (dimension j)

variable (J : Keep k) (B : Table k)

def retain (l : Fin N) (j : Fin M) : Prop := I j = true ∨ ∃ a, J j a = l

noncomputable def refill (v : View k) : View k :=
  save (Matrix.of (fun l j ↦ if retain k I J l j then (read v).1 l j else B l j),(read v).2)

theorem refill_wires :
    Builds (Circuit.wires k) (pull (refill k I J B) (Circuit.wires k)) 0 := by
  have he : pull (refill k I J B) (Circuit.wires k) = Set.range
      (fun j : Index N M (width k) ↦ fun v ↦ bit j (read (refill k I J B v))) := by
    unfold Circuit.wires stored pull batch unpack
    rw [Set.image_image,← Set.range_comp]
    rfl
  rw [he]
  have hb (j : Index N M (width k)) :
      Builds (Circuit.wires k) {fun v ↦ bit j (read (refill k I J B v))} 0 := by
    rcases j with ⟨_|l,c,d⟩
    · simp only [refill,unpack,readView_storeTranscript,bit]
      exact single ⟨_,⟨(none,c,d),rfl⟩,rfl⟩
    · simp only [refill,unpack,readView_storeTranscript,bit,Matrix.of_apply]
      by_cases h : retain k I J l c
      · simp only [ite_eq_left h]
        exact single ⟨_,⟨(some l,c,d),rfl⟩,rfl⟩
      simp only [ite_eq_right h]
      exact .constant _ _
  simpa only [mul_zero] using! bank _ hb

theorem refill_fits {b : ℕ} (hf : Fits k f b) : Fits k (f ∘ refill k I J B) b := by
  intro i
  have h := (hf i).subst (refill k I J B)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((refill_wires k I J B).series h).budget (by omega)

theorem refill_reads : readsEntries k I (f ∘ refill k I J B) J := by
  intro A A' y h1 h2
  simp only [Function.comp_apply,refill,unpack,readView_storeTranscript]
  apply congrArg f
  apply congrArg (storeTranscript (native k))
  refine Prod.ext ?_ rfl
  ext l j
  simp only [Matrix.of_apply]
  split
  next h =>
    rcases h with h|⟨u,rfl⟩
    · exact h1 j h l
    exact h2 j u
  rfl

variable (S : ∀ j, Finset (Fin (dimension j))) (L : ∀ j, Keep j)
    (P : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (hs : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)

include hf hs in
theorem refill_secure (hl : Hard size) (A : ∀ j, Table j) :
    negligible (fun j ↦ ENNReal.ofReal
      (wins j (F j ∘ refill j (incident j (S j)) (L j) (A j)))) := by
  refine entries_secure S (fun j ↦ dimension j - j) P _ (fun j ↦ refill_fits j _ _ _ _ (hf j))
    ?_ hl hs L (fun j ↦ refill_reads j _ _ _ _)
  filter_upwards with j
  have hn : j ≤ dimension j := by
    simp only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (j+1)
    omega
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
