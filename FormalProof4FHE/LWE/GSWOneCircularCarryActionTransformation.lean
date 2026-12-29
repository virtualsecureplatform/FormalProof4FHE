import FormalProof4FHE.LWE.GSWOneCircularRoundCarrySecurity

/-! # Invertible changes of upper columns after receiving the first table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CarryAction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Upper table changes selected by the complete first table -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "Second" => BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Pair" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2)

local notation "Mix" => Matrix (Fin (Nat.choose d 2)) (Fin (Nat.choose d 2)) (ZMod v)
local notation "Test" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2) → ProbComp Bool
local notation "Top" => Report m v d → BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Maps" => Report m v d → Matrix (Fin (Nat.choose d 2)) (Fin (Nat.choose d 2)) (ZMod v)

def act (R : Mix) (U : Second) (Y : Second) : Second :=
  (Y.1 * R + U.1, Y.2 ᵥ* R + U.2)

def convert (R : Maps) (U : Top) (T : Pair) : Pair :=
  (T.1,act (R T.1) (U T.1) T.2)

def fullRank (R : Maps) : Prop := ∀ X, ∃ W : Mix, R X * W = 1 ∧ W * R X = 1

omit [NeZero v] in
theorem after (R W : Mix) (h : R * W = 1) (U Y₀ : Second) :
    act W (-(act W 0 U)) (act R U Y₀) = Y₀ := by
  refine Prod.ext ?_ ?_
  · simp [act,Matrix.add_mul,Matrix.mul_assoc,h]
  simp [act,add_vecMul,vecMul_vecMul,h]

omit [NeZero v] in
theorem injective (R W : Mix) (h : R * W = 1) (U : Second) :
    Function.Injective (act R U) := fun X Y₀ e ↦ by
  rw [← after R W h U X,e,after R W h U Y₀]

theorem table_bijective (R : Maps) (U : Top) (hr : fullRank R) :
    Function.Bijective (convert R U) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨X,Y₀⟩ ⟨X',Y'⟩ h
  have hh : X = X' := congrArg Prod.fst h
  subst X'
  obtain ⟨W,hW,_⟩ := hr X
  exact Prod.ext rfl (injective _ _ hW (U X) (congrArg Prod.snd h))

theorem fair (R : Maps) (U : Top) (hr : fullRank R) (F : Test) :
    score ($ᵗ Pair) (F ∘ convert R U) = score ($ᵗ Pair) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.ofBijective _ (table_bijective R U hr)) _ _ fun _ ↦ rfl

end

/-! ## Conditional law of the new carries under an invertible column change -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "L" => Recycle.Table (Recycle.Vec m d) (Nat.choose d 2)
local notation "H" => Recycle.Table (Recycle.Vec v d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod v
local notation "Second" => BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Ks" => Bits d
local notation "bits" s:arg => binaryEmbed (R := ZMod v) s

local notation "Mix" => Matrix (Fin (Nat.choose d 2)) (Fin (Nat.choose d 2)) (ZMod v)
local notation "Test" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2) → ProbComp Bool
local notation "Top" => Report m v d → BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Maps" => Report m v d → Matrix (Fin (Nat.choose d 2)) (Fin (Nat.choose d 2)) (ZMod v)

def masks (R : Mix) (U : Second) (D : H) : H := rows.symm (rows D * R + U.1)

def result (R : Mix) (U : Second) (s : Ks) (c : Body) :=
  c ᵥ* R + TableShift.phase s U

omit [NeZero v] in
theorem fixed (R : Mix) (U : Second) (s : Ks) (c : Body) (D : H) :
    act R U (encode (bits s) D c) =
      encode (bits s) (masks R U D) (result R U s c) := by
  simp only [act,encode,Recycle.batch,masks,Equiv.apply_symm_apply,result,
    TableShift.phase,add_vecMul,vecMul_vecMul,vecMul_add]
  exact Prod.ext rfl (by dsimp; abel)

theorem permutation (R W : Mix) (h : R * W = 1) (U : Second) :
    Function.Bijective (masks R U) := by
  apply Finite.injective_iff_bijective.mp
  intro X Y hxy
  have h₁ : rows X * R = rows Y * R := add_right_cancel (rows.symm.injective hxy)
  have h₂ := congrArg (fun Z ↦ Z * W) h₁
  simp only [Matrix.mul_assoc,h,Matrix.mul_one] at h₂
  exact rows.injective h₂

def input (z v : ℕ) (s : Ks) (X : L) : Report m v d := (rows X,first z v s (rows X))

def phase (z : ℕ) (R : Maps) (U : Top) (s : Ks) (X : L) : Body :=
  result (R (input z v s X)) (U (input z v s X)) s (carry v s (rows X))

noncomputable def eval (z : ℕ) (s : Ks) (X : L) (c : Body) (F : Test) :=
  𝔼 D : H, accept (F (input z v s X,encode (bits s) D c))

omit [NeZero m] in
theorem real (z : ℕ) (R : Maps) (U : Top) (hr : fullRank R) (s : Ks) (X : L) (F : Test) :
    (𝔼 D : H, accept ((F ∘ convert R U) (view z s X D false))) =
      eval z s X (phase z R U s X) F := by
  obtain ⟨W,hW,_⟩ := hr (input z v s X)
  refine Fintype.expect_equiv (Equiv.ofBijective _
    (permutation _ _ hW (U (input z v s X)))) _ _ fun D ↦ ?_
  simp only [convert,Function.comp_apply,RoundCarry.view,phase,CarryAction.input,fixed,
    Bool.false_eq_true,ite_false,add_zero,Equiv.ofBijective_apply]

end

end FormalProof4FHE.LWE.GSWOneCircular.CarryAction
