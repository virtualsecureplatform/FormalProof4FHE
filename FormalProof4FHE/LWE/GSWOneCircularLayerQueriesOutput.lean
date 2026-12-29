import FormalProof4FHE.LWE.GSWOneCircularRepeatedSwitchTrees

/-! # Adaptive polynomial queries and simultaneous equations on circuit outputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerQueries
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction

open NativeCube (Dual)

open NativeCube (Degree Tree tree_dual)
open SharedLayers (Circuit)
open RepeatedSwitch (bundle)

section

variable {X : Type} {n u d m a t r L c v b : ℕ}
local notation "bank" => Set (X → Bool)

/-- A query may have arbitrary fan-in. Its binary degree after substituting
signals of degree r must be at most v times r. -/
def Bound (v : ℕ) (B : ℝ) (F : Bits c → ℝ) :=
  ∀ {n r : ℕ} {g : Fin c → Bits n → Bool}, (∀ i, Degree r (g i)) →
    Dual (v*r) B (F ∘ bundle g)

def Output (v b : ℕ) (F : Bits c → ℝ) :=
  (∀ y, |F y| ≤ 1) ∧ Bound v (2^b) F

theorem tree_unit {F : Bits c → ℝ} (hf : Tree v b F) (x : Bits c) : |F x| ≤ 1 := by
  induction hf with
  | leaf _ _ ha => exact ha
  | query _ _ _ ih jh => dsimp only; split <;> assumption
  | random μ f _ ih =>
    simpa only [expectation_const,sub_zero] using
      NativeBias.iid_average μ (fun i ↦ f i x) (fun _ ↦ 0)
        (D := 1) (fun i _ ↦ by rw [sub_zero]; exact ih i)

theorem tree {F : Bits c → ℝ} (hf : Tree v b F) : Output v b F :=
  ⟨tree_unit hf,fun {_ _ _} h ↦ tree_dual (RepeatedSwitch.tree h hf)⟩

theorem branch {J : Type} {A B : ℝ} {F G : Bits c → ℝ} (hf : Bound v B F)
    (hg : Bound v A G) {p : J → Bits c → Bool} (hp : ∀ i, Degree v (p i))
    (a : J → Bool) (S : Finset J) :
    Bound v (A+(B+A)) (fun y ↦ if ∀ i ∈ S, p i y = a i then F y else G y) := by
  intro n r g h
  exact ParitySystems.branch (hf h) (hg h)
    (p := fun i ↦ p i ∘ bundle g) (fun i ↦ RepeatedSwitch.substitute h (hp i)) a S

theorem system {J : Type} {p : J → Bits c → Bool} (hp : ∀ i, Degree v (p i))
    (a : J → Bool) (S : Finset J) :
    Output v 0 (fun y ↦ if ∀ i ∈ S, p i y = a i then 1 else 0) := by
  refine ⟨fun y ↦ by dsimp only; split <;> norm_num,?_⟩
  intro n r g h
  rw [pow_zero]
  exact ParitySystems.select (NativeCube.dual_constant (a := 1) (by norm_num))
    (p := fun i ↦ p i ∘ bundle g) (fun i ↦ RepeatedSwitch.substitute h (hp i)) a S

def xor (L : Finset (Fin c)) (y : Bits c) :=
  decide ((∏ i ∈ L, Parity.bitSign (y i)) = -1)

theorem parity (L : Finset (Fin c)) : Degree 1 (xor L) :=
  NativeCube.degree_sum L (g := fun i y ↦ y i) NativeCube.degree_bit

/-- Each fixed choice of coins gives c circuit outputs followed by a
bounded query computation on those c bits. -/
def Reader (W : bank) (m d c v b : ℕ) (D : X → ProbComp Bool) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Fin c → X → Bool)
      (F : I → Bits c → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i j, Circuit W m d (f i j)) ∧ (∀ i, Output v b (F i)) ∧
    ∀ x, Sketch.accept (D x) = ∑ i, p i * F i (fun j ↦ f i j x)

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerQueries
