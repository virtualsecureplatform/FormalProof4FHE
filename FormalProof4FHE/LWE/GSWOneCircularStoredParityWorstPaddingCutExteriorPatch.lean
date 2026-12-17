import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorList

/-! # Changing the vertex guesses only inside the hidden block -/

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

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Tangent.Clique.Direct.Flip.Original (size size_eq)

def patchGuess (σ : Order d k) (t : Secret k) (b : extBits) : Secret k :=
  join σ Bool (((join σ Bool).symm t).1,b)

noncomputable def patchHit (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (t : Secret k) (g : extBits → Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (∃ a, g (disclose k σ s) a
    (vertexRows k A s e (patchGuess k σ t (disclose k σ s))) = s))

theorem patch_transfer (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (J M : Polynomial ℕ)
    (t : Secret k) (g : extBits → Fin (M.eval k) → System k → Secret k)
    (hg : ∀ b a o, Builds (systemWires k) {fun X ↦ g b a X o} (J.eval k)) :
    ∃ f : extBits → Fin (((size+1)*M).eval k) → System k → Secret k,
      (∀ b a o, Builds (systemWires k) {fun X ↦ f b a X o} ((injectCost+J).eval k)) ∧
      patchHit k hk r σ t g ≤ exteriorHit k hk r σ f := by
  let u : Fin (((size+1)*M).eval k) ≃ Fin (N+1) × Fin (M.eval k) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin,Polynomial.eval_mul,Polynomial.eval_add,
        Polynomial.eval_one,size_eq])
  let v := fun b ↦ vertexModel k (patchGuess k σ t b)
  let f := fun b a ↦ g b (u a).2 ∘ addRows k (labelOffset k (v b (u a).1))
  refine ⟨f,?_,?_⟩
  · intro b a o
    rw [Polynomial.eval_add]
    simpa only [f,pull,Set.image_singleton,Function.comp_def] using!
      (add_rows_gates k (by omega) (labelOffset k (v b (u a).1))).series
        ((hg b (u a).2 o).subst (addRows k (labelOffset k (v b (u a).1))))
  unfold patchHit exteriorHit rowMean
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  let b := disclose k σ s
  let y := v b (layerIndex k s)
  let H := fun A ↦ flag (∃ a, g b a (labelledRows k A s (rowNoise k hk r e) (y.eval k s)) = s)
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
    refine ⟨u.symm (layerIndex k s,a),?_⟩
    simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
    rw [← label_simulate] at ha
    exact ha
  split <;> norm_num

noncomputable def blockHit (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (g : extBits → Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ 𝔼 t : Secret k, flag (∃ a, g (disclose k σ s) a
    (vertexRows k A s e (patchGuess k σ t (disclose k σ s))) = s))

theorem block_mean (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (g : extBits → Fin m → System k → Secret k) :
    blockHit k hk r σ g = 𝔼 t, patchHit k hk r σ t g := by
  simp only [blockHit,patchHit,rowMean]
  have swap {α : Type} [Fintype α] (p : ProbComp α) (F : Secret k → α → ℝ) :
      (𝔼 z, expectation p (F z)) = expectation p (fun x ↦ 𝔼 z, F z x) := by
    simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]
  rw [swap]
  apply congrArg (expectation _)
  funext s
  rw [swap]
  apply congrArg (expectation _)
  funext e
  rw [Finset.expect_comm]



theorem block_hit_hard {dim : ℕ → ℕ} (hl : Hard dim) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (σ : Order (dim i) i)
        (g : Prediction.Bits (dimension i - dim i) → Fin (M.eval i) → System i → Secret i),
        (∀ b a o, Builds (systemWires i) {fun X ↦ g b a X o} (J.eval i)) →
        blockHit i hk r σ g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := exterior_list_hard hl (injectCost+J) ((size+1)*M)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r σ g hg
  rw [block_mean]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret i)) (ε i)]
  apply Finset.expect_le_expect
  intro t _
  obtain ⟨f,hf,ht⟩ := patch_transfer i hk r σ J M t g hg
  exact ht.trans (hi' hk r σ f hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
