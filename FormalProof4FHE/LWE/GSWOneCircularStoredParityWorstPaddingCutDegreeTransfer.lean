import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDegreeView

/-! # Removing a polynomial menu of affine corrections on the native rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)


open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def affineHit (hk : 3 ≤ k) (r : Slots k)
    (v : Fin (N+1) → LabelModel k) (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (∃ a,
    g a (labelledRows k A s e ((v (layerIndex k s)).eval k s)) = s))

theorem plain_list_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        labelRecovery i hk r (fun _ _ _ _ ↦ false) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := independent_cut_secure hl (foldListCost J M)
  refine ⟨_,negligible_ofReal_add collision_small hε,?_⟩
  filter_upwards [narrow_fold_radius] with i hb
  intro hk r g hf
  have hu := h i hk r (fun _ ↦ false) _ (fold_list_gates i (by omega) J M g hf
    (narrowPrecision i))
  rw [← native_uniform_gap,native_rows] at hu
  exact (label_fold_bound i hk r _ g).trans ((sub_le_iff_le_add'.mp (abs_le.mp hu).2).trans
    (add_le_add (fold_uniform i hk g _ hb) le_rfl))

theorem affine_transfer (hk : 3 ≤ k) (r : Slots k) (J M : Polynomial ℕ)
    (v : Fin (N+1) → LabelModel k) (g : Fin (M.eval k) → System k → Secret k)
    (hg : ∀ a o, Builds (systemWires k) {fun X ↦ g a X o} (J.eval k)) :
    ∃ f : Fin (((size+1)*M).eval k) → System k → Secret k,
      (∀ a o, Builds (systemWires k) {fun X ↦ f a X o} ((injectCost+J).eval k)) ∧
      affineHit k hk r v g ≤ labelRecovery k hk r (fun _ _ _ _ ↦ false) f := by
  let d : Fin (((size+1)*M).eval k) ≃ Fin (N+1) × Fin (M.eval k) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin,Polynomial.eval_mul,Polynomial.eval_add,
        Polynomial.eval_one,size_eq])
  let f := fun a ↦ g (d a).2 ∘ addRows k (labelOffset k (v (d a).1))
  refine ⟨f,?_,?_⟩
  · intro a o
    rw [Polynomial.eval_add]
    simpa only [f,pull,Set.image_singleton,Function.comp_def] using!
      (add_rows_gates k (by omega) (labelOffset k (v (d a).1))).series
        ((hg (d a).2 o).subst (addRows k (labelOffset k (v (d a).1))))
  unfold affineHit labelRecovery rowMean
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  let y := v (layerIndex k s)
  let H := fun A ↦ flag (∃ a, g a (labelledRows k A s (rowNoise k hk r e) (y.eval k s)) = s)
  have ht : (𝔼 A, H A) = 𝔼 C, H (C - labelShift k y) :=
    (Fintype.expect_equiv (Equiv.subRight (labelShift k y)) _ H (fun _ ↦ rfl)).symm
  refine ht.le.trans (Finset.expect_le_expect ?_)
  intro C _
  simp only [H,flag]
  split
  · rename_i h
    obtain ⟨a,ha⟩ := h
    apply le_of_eq
    symm
    apply ite_eq_left
    refine ⟨d.symm (layerIndex k s,a),?_⟩
    simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
    rw [← label_simulate] at ha
    exact ha
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
