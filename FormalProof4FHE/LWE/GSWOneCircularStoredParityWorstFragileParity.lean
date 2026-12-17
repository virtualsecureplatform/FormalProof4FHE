import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileCorrelation

/-! # Uniform parity bias for the hidden prediction errors -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

def sign (b : Bool) : ℝ := if b then 1 else -1

def character {n : ℕ} (S : Finset (Fin n)) (s : Bits n) := ∏ i ∈ S, sign (s i)

theorem abs_character {n : ℕ} (S : Finset (Fin n)) (s : Bits n) : |character S s| = 1 := by
  rw [character,Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ by unfold sign; split <;> simp

theorem balanced_character {n : ℕ} {S : Finset (Fin n)} (hs : S.Nonempty) :
    (𝔼 s, character S s) = 0 := by
  obtain ⟨i,hi⟩ := hs
  have h (s : Bits n) : -character S s = character S (Prediction.toggle i s) := by
    unfold character
    rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase _ (fun j ↦
      sign (Prediction.toggle i s j)) hi,← neg_mul]
    congr 1
    · cases h : s i <;> simp [Prediction.toggle,sign,h]
    apply Finset.prod_congr rfl
    intro j hj
    simp [Prediction.toggle,(Finset.mem_erase.mp hj).1]
  have ht := Fintype.expect_equiv (Prediction.toggle i)
    (fun s ↦ -character S s) (character S) h
  rw [Finset.expect_neg_distrib] at ht
  linarith

def errorSign (a : Secret k) (i : I) (x : Secret k × Batch k) :=
  sign (hiddenBits k e x.1 i) * sign (f (save (revise k e a x.1 x.2)) (e (.inl i)))

theorem sign_unit (a : Secret k) (i : I) (x : Secret k × Batch k) :
    errorSign k f e a i x * errorSign k f e a i x = 1 := by
  unfold errorSign sign
  split_ifs <;> norm_num

theorem read_parity (S : Finset I) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    SignedCost k (S.card*(B.eval k+1))
      (fun X ↦ ∏ i ∈ S, sign (f (save X) (e (.inl i)))) := by
  apply signed_prod k S (B.eval k) (fun i X ↦ sign (f (save X) (e (.inl i))))
  intro i
  exact ⟨_,hf (e (.inl i)),fun _ ↦ rfl⟩

def biasBound (a : Secret k) (δ : ℝ) : Prop :=
  ∀ S : Finset I, S.Nonempty →
    |expectation (freshJoint k) (fun x ↦ ∏ i ∈ S, errorSign k f e a i x)| ≤ δ

theorem parity_uniform (hl : Hard depth) (B : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 ≤ δ j) ∧ negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (F : Guess j), Fits j F (B.eval j) → ∀ (E : LayoutAt depth j) a, biasBound j F E a (δ j) := by
  let P := (Polynomial.X + 1)^2*(B+1)
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun j ↦ max 0 (2*(ε j + ε j)),fun _ ↦ le_max_left _ _,?_,?_⟩
  · refine negligible_of_le ?_ (scaled 2 (negligible_ofReal_add hε hε))
    intro j
    simp [ENNReal.ofReal_max]
  intro j F hf E a S hs
  obtain ⟨u,hg,he⟩ := read_parity j F E S B hf
  have hc : S.card ≤ depth j := by simpa using S.card_le_univ
  have hd : Within P j (fun v ↦ pure (u v)) := by
    apply point_mix
    unfold P
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    exact hg.budget (Nat.mul_le_mul_right _ hc)
  simp only [errorSign,Finset.prod_mul_distrib,he]
  refine le_trans ?_ (le_max_right _ _)
  exact correlation j E u (fun Z t ↦ hu j _ hd E (fun _ ↦ Z) (fun _ ↦ t)
    (fun _ ↦ ⟨0,by simp⟩)) a (character S) (abs_character S) (balanced_character hs)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
