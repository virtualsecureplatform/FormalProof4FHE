import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountResidual

/-! # Replacing all residual masks independently -/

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



open Fragile (freshJoint)
open Correction.Affine.Rigidity.Public (swap)

variable (B : Table k)

def resetMask (v : View k) : View k := save (mix k I (read v).1 B,(read v).2)

theorem resetMask_wires :
    Builds (Circuit.wires k) (pull (resetMask k I B) (Circuit.wires k)) 0 := by
  have he : pull (resetMask k I B) (Circuit.wires k) = Set.range
      (fun j : Index N M (width k) ↦ fun v ↦ bit j (read (resetMask k I B v))) := by
    unfold Circuit.wires stored pull batch unpack
    rw [Set.image_image,← Set.range_comp]
    rfl
  rw [he]
  have hb (j : Index N M (width k)) :
      Builds (Circuit.wires k) {fun v ↦ bit j (read (resetMask k I B v))} 0 := by
    rcases j with ⟨_|l,c,d⟩
    · simp only [resetMask,unpack,readView_storeTranscript,bit]
      exact single ⟨_,⟨(none,c,d),rfl⟩,rfl⟩
    · simp only [resetMask,unpack,readView_storeTranscript,bit,mix,Matrix.of_apply]
      by_cases h : I c = true
      · simp only [ite_eq_left h]
        exact single ⟨_,⟨(some l,c,d),rfl⟩,rfl⟩
      simp only [ite_eq_right h]
      exact .constant _ _
  simpa only [mul_zero] using! bank _ hb

theorem resetMask_fits {b : ℕ} (hf : Fits k f b) : Fits k (f ∘ resetMask k I B) b := by
  intro i
  have h := (hf i).subst (resetMask k I B)
  unfold pull at h
  rw [Set.image_singleton] at h
  exact ((resetMask_wires k I B).series h).budget (by omega)


theorem reset_reads : readsEntries k I (f ∘ resetMask k I B) (m := 0) (fun _ ↦ Fin.elim0) := by
  intro A A' y h _
  simp only [Function.comp_apply,resetMask,unpack,readView_storeTranscript]
  have e : mix k I A B = mix k I A' B := by
    ext l j
    cases hj : I j
    · simp [mix,hj]
    simp [mix,hj,h j hj l]
  rw [e]

theorem worst_reset :
    ∃ t : Table k, ∀ u, wins k (f ∘ resetMask k I u) ≤ wins k (f ∘ resetMask k I t) := by
  obtain ⟨t,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun u ↦ wins k (f ∘ resetMask k I u)) Finset.univ_nonempty
  exact ⟨t,fun u ↦ h u (Finset.mem_univ _)⟩

variable (S : ∀ j, Finset (Fin (dimension j)))
    (P : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (hs : ∀ᶠ j in Filter.atTop, scale j ^ 4 + (S j).card ≤ dimension j)

include hf hs in
theorem reset_secure (hl : Hard size) :
    negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ Table j) fun t ↦
      wins j (F j ∘ resetMask j (incident j (S j)) t))) := by
  choose t ht using fun j ↦ worst_reset j (incident j (S j)) (F j)
  refine negligible_of_le ?_ (entries_secure S (fun _ ↦ 0) P
    (fun j ↦ F j ∘ resetMask j (incident j (S j)) (t j))
    (fun j ↦ resetMask_fits j _ _ _ (hf j)) ?_ hl hs (fun _ _ ↦ Fin.elim0)
    (fun j ↦ reset_reads j _ _ _))
  · intro j
    apply ENNReal.ofReal_le_ofReal
    rw [← expectation_const ($ᵗ Table j) (wins j _)]
    exact Span.mono_E _ (ht j)
  filter_upwards [hs,Filter.eventually_ge_atTop 31] with j hj hj'
  have := charge_bound j hj'
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
