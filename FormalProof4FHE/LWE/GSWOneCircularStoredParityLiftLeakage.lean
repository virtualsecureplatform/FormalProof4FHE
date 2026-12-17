import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftRestriction

/-! # A simultaneous binary LWE bound on partial secret assignments -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

def translated (D : View k → Bool) (z : Batch k) : ViewObserver k :=
  fun v ↦ pure (D (save (unpack (native k) (publicSamples k) v + z)))

noncomputable def bit (D : View k → Bool) (X : Batch k) : ℝ :=
  if D (save X) then 1 else 0

theorem law (D : View k → Bool) (z : Batch k) :
    |advantageAt k (bit k D) z| =
    (Z >>= translated k D z).boolDistAdvantage (U >>= translated k D z) := by
  have he : evalDist (U >>= translated k D z) =
      evalDist (($ᵗ Batch k) >>= fun X ↦ pure (D (save X))) := by
    simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
      translated,unpack,readView_storeTranscript]
    exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective z)
      (fun X ↦ pure (D (save X)))
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl he,PartialSearch.event,PartialSearch.event]
  simp only [advantageAt,mean,bit,source,Pair.instanceDraw,Span.bind_E,expectation_pure,
    zero,embeddedBatchProblem,LearningWithErrors.distr,expectation_map,
    translated,unpack,readView_storeTranscript,Correction.output]
  rw [Public.swap]
  rfl

abbrev Tests (b : ℕ) := {D : View k → Bool // Builds (wires k) {D} b}

theorem maximum (b : ℕ) :
    ∃ (D : Tests k b) (z : Batch k), ∀ (F : Tests k b) (y : Batch k),
      |advantageAt k (bit k F.val) y| ≤ |advantageAt k (bit k D.val) z| := by
  let _ : Nonempty (Tests k b) := ⟨⟨fun _ ↦ false,(Builds.constant _ _).budget (Nat.zero_le _)⟩⟩
  obtain ⟨⟨D,z⟩,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun p : Tests k b × Batch k ↦ |advantageAt k (bit k p.1.val) p.2|) Finset.univ_nonempty
  exact ⟨D,z,fun F y ↦ h (F,y) (Finset.mem_univ _)⟩

theorem uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j (D : View j → Bool), Builds (wires j) {D} (P.eval j) →
        ∀ z, |advantageAt j (bit j D) z| ≤ ε j := by
  choose D z h using fun j ↦ maximum j (P.eval j)
  let O := fun j ↦ translated j (D j).val (z j)
  have hs : Small O (queryPoly P) := by
    intro j
    rw [query_eval]
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ v ↦ (D j).val
      (storeTranscript (native j) (unpack (native j) (publicSamples j) v + z j)),
      fun _ ↦ zero_le_one,by simp,fun _ ↦ ?_,?_⟩
    · exact (translate (native j) (publicSamples j)
        (show modulus j = 2^width j by unfold modulus; rfl) _ (D j).property (z j)).budget
          (Nat.le_succ _)
    intro x
    simp [O,translated]
  have hu := Restriction.wide_negligible (r := dimension)
    (fun j ↦ liftObserver (native j) (dimension j) (publicSamples j) (O j))
    (zero_native _ hl hs)
  refine ⟨fun j ↦ |advantageAt j (bit j (D j).val) (z j)|,?_,fun j F hf y ↦ h j ⟨F,hf⟩ y⟩
  simp_rw [law,zero_advantage]
  exact hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
