import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileErase

/-! # Disjoint sets of altered bodies from affine lines -/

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


open Correction.Affine.Rigidity.Public.Rows (index)
open GSWQuadraticPreimageGSW

theorem removed_eq (s : Secret k) :
    removed k e s = (0,Restriction.internal e g PP (((Restriction.join e Bool).symm s).1)) := by
  refine Prod.ext ?_ rfl
  ext i j
  change Sum.elim (0 : Masks (modulus k) (r k) M)
    (0 : Masks (modulus k) (N-r k) M) (e.symm i) j = 0
  cases e.symm i <;> rfl

theorem untouched (s : Secret k) (j : Fin M) (h : Avoid.touches e g PP j = false) :
    (removed k e s).2 j = 0 := by
  rw [removed_eq]
  exact Avoid.safe e g PP j h _

theorem passes_of_correct (s : Secret k) (X : Batch k) (hx : X ∈ support (fixedKey s))
    (h : f (altered k e s (save X)) = s) : passes k f e s X := by
  unfold passes altered at *
  rw [readView_storeTranscript] at h
  rw [readView_storeTranscript,test_iff,h]
  intro j
  have hz := untouched k e s (index k j) (by
    change Avoid.touches e g PP (Fin.castAdd (columns g N)
      (Fin.castLE (Correction.Affine.Rigidity.Public.Rows.available k) j)) = false
    simp only [Avoid.touches,Fin.addCases_left])
  have ha := passes_prefix k s X (valid k s X hx) j
  have hm : (removed k e s).1 = 0 := by rw [removed_eq]
  simpa only [Function.comp_apply,Prod.fst_sub,Prod.snd_sub,hm,sub_zero,Pi.sub_apply,hz] using ha

def prime (j : ℕ) := Nat.find (Nat.exists_prime_lt_and_le_two_mul (scale j ^ 3)
  (by unfold scale; positivity))

theorem spec (j : ℕ) :
    Nat.Prime (prime j) ∧ scale j ^ 3 < prime j ∧ prime j ≤ 2 * scale j ^ 3 :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul _ (by unfold scale; positivity))

instance (j : ℕ) : Fact (prime j).Prime := ⟨(spec j).1⟩

theorem fits_grid : depth k * prime k ≤ N := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  rw [hn]
  exact (Nat.mul_le_mul_left _ (spec k).2.2).trans (by unfold depth; exact le_of_eq (by ring))

def grid (i : Fin (prime k ^ 2)) : LayoutAt depth k :=
  Interaction.layout (Lines.size (fits_grid k) i).ge

theorem in_line (i : Fin (prime k ^ 2)) (u : Fin N)
    (h : Avoid.inside (grid k i) u = true) :
    u ∈ Lines.line (fits_grid k) i := by
  let hsize := (Lines.size (fits_grid k) i).ge
  apply Interaction.inside_sub hsize
  obtain ⟨a,rfl⟩ := (grid k i).surjective u
  simp only [Avoid.inside,Equiv.symm_apply_apply] at h
  cases a with
  | inl a => exact ((Interaction.inside hsize).orderIsoOfFin (Interaction.inside_card hsize) a).property
  | inr a => contradiction

theorem disjoint_bodies (i j : Fin (prime k ^ 2)) (u : Fin M)
    (hi : Avoid.touches (grid k i) g PP u = true)
    (hj : Avoid.touches (grid k j) g PP u = true) : i = j := by
  have hp : depth k ≤ prime k :=
    (Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k)
      (by decide : 2 ≤ 3)).trans (spec k).2.1.le
  revert hi hj
  refine Fin.addCases (m := PP) (n := columns g N) (fun _ ↦ ?_) (fun c ↦ ?_) u
  · simp [Avoid.touches]
  simp only [Avoid.touches,Fin.addCases_right]
  cases hc : (fullLayout g N).coordinate c with
  | none => simp
  | some v =>
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨hne,ha⟩,hb⟩ ⟨⟨_,hc'⟩,hd⟩
    exact Lines.unique hp (fits_grid k) hne (in_line k i _ hb) (in_line k i _ ha)
      (in_line k j _ hd) (in_line k j _ hc')

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
