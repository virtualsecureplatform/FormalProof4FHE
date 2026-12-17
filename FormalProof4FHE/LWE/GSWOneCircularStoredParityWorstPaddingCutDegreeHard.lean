import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDegreeTransfer

/-! # Recovery from incident sums on the genuine quadratic distribution -/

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


open Tangent.Clique.Direct.Flip.Original (size)

def degreeCovers (g : Fin m → System k → Secret k) (X : System k) (s : Secret k) :=
  ∀ Y, degreeView k Y = degreeView k X → ∃ a, g a Y = s

noncomputable def degreeSuccess (hk : 3 ≤ k) (r : Slots k)
    (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (degreeCovers k g (equations k A s e) s))

noncomputable def genuineSuccess (hk : 3 ≤ k) (r : Slots k)
    (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (∃ a, g a (equations k A s e) = s))

theorem degree_success_eq (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k)
    (hg : ∀ X Y, degreeView k X = degreeView k Y → Set.range (fun a ↦ g a X) =
      Set.range (fun a ↦ g a Y)) :
    degreeSuccess k hk r g = genuineSuccess k hk r g := by
  have he (X : System k) (s : Secret k) : degreeCovers k g X s ↔ ∃ a, g a X = s := by
    refine ⟨fun h ↦ h X rfl,?_⟩
    intro h Y hY
    change s ∈ Set.range (fun a ↦ g a Y)
    rw [hg Y X hY]
    exact h
  simp only [degreeSuccess,genuineSuccess,he]

theorem degree_success_bound (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k) :
    ∃ v : Fin (N+1) → LabelModel k, degreeSuccess k hk r g ≤ affineHit k hk r v g := by
  choose v hv using degree_model k (by omega)
  refine ⟨v,?_⟩
  unfold degreeSuccess affineHit rowMean
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  apply Finset.expect_le_expect
  intro A _
  simp only [flag]
  split
  · rename_i h
    rw [ite_eq_left (h _ (degree_view_eq k A s _ _ (hv _ s rfl)))]
  split <;> norm_num

theorem degree_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        degreeSuccess i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plain_list_hard hl (injectCost+J) ((size+1)*M)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r g hg
  obtain ⟨v,hv⟩ := degree_success_bound i hk r g
  obtain ⟨f,hf,ht⟩ := affine_transfer i hk r J M v g hg
  exact hv.trans (ht.trans (hi' hk r f hf))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
