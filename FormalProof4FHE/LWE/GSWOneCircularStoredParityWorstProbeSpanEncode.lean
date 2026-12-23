import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanInterpolate

/-! # Representing the response by a short XOR of public probes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {I : Type} {n : ℕ}

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩

def dot (T : Finset I) (a b : I → Bool) :=
  T.fold Bool.xor false (fun i ↦ a i && b i)

theorem dot_insert (T : Finset I) (i : I) (hi : i ∉ T) (a b : I → Bool) :
    dot (insert i T) a b = ((a i && b i) ^^ dot T a b) := by
  simp [dot,Finset.fold_insert hi]

theorem dot_add (T : Finset I) (a b c : I → Bool) :
    dot T (fun j ↦ a j ^^ b j) c = (dot T a c ^^ dot T b c) := by
  induction T using Finset.induction_on with
  | empty => simp [dot]
  | @insert i T hi ih =>
    rw [dot_insert T i hi,dot_insert T i hi,dot_insert T i hi,ih]
    cases c i <;> simp [Bool.xor_left_comm]

theorem dot_unit (T : Finset I) (i : I) (b : I → Bool) :
    dot T (fun j ↦ decide (j = i)) b = if i ∈ T then b i else false := by
  induction T using Finset.induction_on with
  | empty => simp [dot]
  | @insert j T hj ih =>
    rw [dot_insert T j hj,ih]
    by_cases h : j = i
    · subst j; simp [hj]
    simp [h,Ne.symm h]

variable [Fintype I]

def encode (A : I → Prediction.Bits n) (c : I → Bool) : Prediction.Bits n :=
  fun j ↦ dot Finset.univ c (fun i ↦ A i j)

theorem encoded {r d : ℕ} (F : Prediction.Bits r → Prediction.Bits n)
    (h : ∀ i, Degree.Low d (fun x ↦ F x i)) (x : Prediction.Bits r) :
    ∃ c, encode (fun i : ↥(probes r d) ↦ F i.val) c = F x := by
  let A := fun i : ↥(probes r d) ↦ F i.val
  apply interpolate d F h (fun y ↦ ∃ c, encode A c = y) _ _ x
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨fun j ↦ a j ^^ b j,funext fun j ↦ dot_add _ a b _⟩
  intro y hy
  let i : ↥(probes r d) := ⟨y,hy⟩
  refine ⟨fun j ↦ decide (j = i),?_⟩
  funext j
  unfold encode
  convert (dot_unit Finset.univ i (fun u ↦ A u j)).trans (ite_eq_left (Finset.mem_univ i)) using 2
  funext l
  simp

def system (a : I → Fin n) (A : I → Prediction.Bits n) (y : Prediction.Bits n) :
    Eliminate.Map n := fun x j ↦ x j ^^ y j ^^ encode A (x ∘ a) j

theorem system_flat (a : I → Fin n) (A : I → Prediction.Bits n) (y : Prediction.Bits n) :
    Flat (system a A y) := by
  intro x z w
  funext j
  simp only [system,encode,Eliminate.mix,Function.comp_def,dot_add]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem system_fixed (a : I → Fin n) (A : I → Prediction.Bits n) (y x : Prediction.Bits n) :
    system a A y x = x ↔ encode A (x ∘ a) = y := by
  rw [funext_iff,funext_iff (f := encode A (x ∘ a))]
  apply forall_congr'
  intro j
  unfold system
  cases x j <;> cases y j <;> cases encode A (x ∘ a) j <;> decide

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
