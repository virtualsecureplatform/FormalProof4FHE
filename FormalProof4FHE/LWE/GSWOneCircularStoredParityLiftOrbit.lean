import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftFull

/-! # Transferring a full-view SIS solver after replacing hidden pair pivots -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

variable {d l : ℕ} (e : Fin d ⊕ Fin l ≃ Fin (dimension k))
  (hg : 0 < (native k).levels)
local notation "Z" => Orbit.Pivots (modulus k) d
local notation "replace" => Orbit.complete e (native k) (publicSamples k) hg

theorem public_fixed (X : Batch k) (z : Z) (j : Fin (rows k)) :
    (replace X z).2 (index k j) = X.2 (index k j) := by
  change (replace X z).2 (publicColumn (native k) (Fin.castLE (available k) j)) =
    X.2 (publicColumn (native k) (Fin.castLE (available k) j))
  have hh (u : Z) : Orbit.spread e (native k) (publicSamples k) u
      (publicColumn (native k) (Fin.castLE (available k) j)) = 0 := by
    unfold Orbit.spread publicColumn
    rw [Fin.addCases_left]
  unfold Orbit.complete Orbit.erase
  change (_ - _ + _ : Body k) _ = _
  rw [Pi.add_apply,Pi.sub_apply,hh,hh,sub_zero,add_zero]

theorem unchanged (H : HSeed k) (X : Batch k) (z : Z) :
    matrix k H (save (replace X z)) = matrix k H (save X) := by
  have h : (replace X z).2 ∘ index k = X.2 ∘ index k := funext (public_fixed k e hg X z)
  simp only [matrix,readView_storeTranscript,compress,AddMonoidHom.coe_mk,ZeroHom.coe_mk,h]
  rfl

noncomputable def cost (D : Test k) :=
  LearningWithErrors.realAdvantage (binary d M (fresh k))
    (Orbit.test e (native k) (publicSamples k) hg (observe k D))

def randomized (D : Test k) :=
  K >>= Orbit.randomize e (native k) (publicSamples k) hg (observe k D)

theorem ordinary (D : Test k) :
    (randomized k e hg D).boolDistAdvantage (U >>= observe k D) = cost k e hg D := by
  rw [cost,Orbit.test,advantage_eq_boolDistAdvantage]
  change _ = |Extrapolate.delta (LearningWithErrors.distr (binary d M (fresh k)))
    (LearningWithErrors.uniformDistr (binary d M (fresh k))) (Restriction.reduce e (native k) (publicSamples k)
      (Orbit.randomize e (native k) (publicSamples k) hg (observe k D)))|
  rw [Avoid.simulate _ _ _ _ _ (Orbit.stable e (native k) (publicSamples k) hg (observe k D))]
  unfold Extrapolate.delta Extrapolate.score ProbComp.boolDistAdvantage randomized
  rw [probOutput_congr rfl (Orbit.uniform_law e (native k) (publicSamples k) hg (observe k D))]

theorem transfer (D : Test k) :
    (randomized k e hg D).boolDistAdvantage (($ᵗ Columns k) >>= simulate k D) ≤
      cost k e hg D + loss k := by
  rw [← ordinary]
  exact (ProbComp.boolDistAdvantage_triangle _ (U >>= observe k D) _).trans
    (add_le_add le_rfl (uniform k D))

noncomputable def success (S : Solver k) :=
  Pr[= true | randomized k e hg (check k S)].toReal

theorem sis (S : Solver k) :
    success k e hg S ≤ cost k e hg (check k S) + loss k +
      successOn k (solve k S) ($ᵗ Columns k) := by
  unfold success successOn
  rw [check_eq]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans (transfer k e hg (check k S)))

theorem binary (S : Solver k) (hk : 8 * Dual.limit k < modulus k) :
    success k e hg S ≤ cost k e hg (check k S) + loss k +
      2 * LearningWithErrors.realAdvantage (Dual.problem k) (Dual.test k (solve k S)) :=
  (sis k e hg S).trans (add_le_add le_rfl (Dual.finite k _ hk))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
