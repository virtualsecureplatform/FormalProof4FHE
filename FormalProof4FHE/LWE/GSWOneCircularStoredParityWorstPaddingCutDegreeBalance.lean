import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDegreeHard

/-! # Uniform changes of the upper digits with zero incident sums -/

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


abbrev Balanced := (degrees k (A := Z)).ker

def balanceModel (v : LabelModel k) (z : Balanced k) : LabelModel k :=
  ⟨v.bias + z.val,v.coeff⟩

theorem balance_eval (v : LabelModel k) (z : Balanced k) (s : Secret k) :
    (balanceModel k v z).eval k s = v.eval k s + z.val := by
  simp only [balanceModel,LabelModel.eval]
  abel

theorem balance_average (x y : Edge k → Z) (h : degrees k x = degrees k y)
    (G : (Edge k → Z) → ℝ) :
    (𝔼 z : Balanced k, G (x + z.val)) = 𝔼 z : Balanced k, G (y + z.val) := by
  let d : Balanced k := ⟨x-y,by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]⟩
  apply Fintype.expect_equiv (Equiv.addRight d)
  intro z
  change G (x + z.val) = G (y + (z.val + (x-y)))
  congr 1
  abel

noncomputable def balancedHit (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ 𝔼 z : Balanced k, flag (∃ a,
    g a (labelledRows k A s e (productBit k s + z.val)) = s))

theorem balanced_view (A : Coefficients k) (s : Secret k) (e : NoiseT) (z : Balanced k) :
    degreeView k (labelledRows k A s e (productBit k s + z.val)) =
      degreeView k (equations k A s e) := by
  apply degree_view_eq
  rw [map_add,show degrees k z.val = 0 from z.property,add_zero]

theorem balanced_mean (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k)
    (v : Fin (N+1) → LabelModel k)
    (hv : ∀ w s, layerIndex k s = w → degrees k ((v w).eval k s) = degrees k (productBit k s)) :
    balancedHit k hk r g =
      𝔼 z : Balanced k, affineHit k hk r (fun w ↦ balanceModel k (v w) z) g := by
  have he (s : Secret k) (e : NoiseT) (A : Coefficients k) :
      (𝔼 z : Balanced k, flag (∃ a, g a (labelledRows k A s e (productBit k s + z.val)) = s)) =
      𝔼 z : Balanced k, flag (∃ a, g a (labelledRows k A s e
        ((balanceModel k (v (layerIndex k s)) z).eval k s)) = s) := by
    simp only [balance_eval]
    exact balance_average k _ _ (hv _ s rfl).symm
      (fun x ↦ flag (∃ a, g a (labelledRows k A s e x) = s))
  simp only [balancedHit,affineHit,rowMean,he]
  have swap {α : Type} [Fintype α] (p : ProbComp α) (F : Balanced k → α → ℝ) :
      (𝔼 z, expectation p (F z)) = expectation p (fun x ↦ 𝔼 z, F z x) := by
    simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]
  rw [swap]
  apply congrArg (expectation _)
  funext s
  rw [swap]
  apply congrArg (expectation _)
  funext e
  rw [Finset.expect_comm]

open Tangent.Clique.Direct.Flip.Original (size)

theorem balanced_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        balancedHit i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plain_list_hard hl (injectCost+J) ((size+1)*M)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r g hg
  choose v hv using degree_model i (by omega)
  rw [balanced_mean i hk r g v hv]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Balanced i)) (ε i)]
  apply Finset.expect_le_expect
  intro z _
  obtain ⟨f,hf,ht⟩ := affine_transfer i hk r J M (fun w ↦ balanceModel i (v w) z) g hg
  exact ht.trans (hi' hk r f hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
