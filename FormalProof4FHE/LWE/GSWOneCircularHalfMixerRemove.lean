import FormalProof4FHE.LWE.GSWOneCircularHalfMixerInput

/-! # Canceling the other offsets at twice the size of the translated term -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HalfMixer
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SampleMix (offset fixed)

open ProjectedTags (phase)
open SharedColumn (row)

/-! ## Canceling the other terms by a small change of the coefficients -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "n" => Nat.choose d 2
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

theorem move (c : Col) (s : Ks) (P : Tr) (e u y a m z : Ys) (hc : y c = u c)
    (hu : ∀ j, u j + a j * (2*(u c + phase s P c)) = y j) :
    row c ((2:R) • (a+m)) ((2:R) • z) (e+u+phase s P) =
      row c ((2:R) • m) ((2:R) • ((fun j ↦ a j * e c) + z)) (e+y+phase s P) := by
  funext j
  simp only [SharedColumn.row,offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc]
  linear_combination hu j

theorem remove (c : Col) (P : Tr) (S t B : ℕ) (s : Ks) (e u y a : Ys)
    (he : (mag (e c)).natAbs ≤ B)
    (ha : ∀ j, (mag (a j)).natAbs ≤ 1)
    (hc : y c = u c)
    (hu : ∀ j, u j + a j * (2*(u c + phase s P c)) = y j) (F : Test) :
    |score (fixed s (e+u)) (applyAt c P S t F) -
      score (fixed s (e+y)) (applyAt c P S t F)| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t B := by
  rw [evaluate,evaluate]
  have hz (j : Col) : (mag (a j * e c)).natAbs ≤ B := by
    refine (centeredRepr_mul_natAbs_le _ _).trans ?_
    simpa only [one_mul] using Nat.mul_le_mul (ha j) he
  refine SampleMix.joint S t a (fun j ↦ a j * e c) 1 B ha hz
    (fun m z ↦ fixed s (row c ((2:R) • m) ((2:R) • z) (e+u+phase s P)) >>= shift (-P) F)
    (fun m z ↦ fixed s (row c ((2:R) • m) ((2:R) • z) (e+y+phase s P)) >>= shift (-P) F) ?_
  intro m z
  rw [move c s P e u y a m z hc hu]

theorem erase (c : Col) (P : Tr) (S t B : ℕ) (s : Ks) (e u : Ys) (H : R)
    (he : (mag (e c)).natAbs ≤ B)
    (ho : ∀ j, j ≠ c → u j = 0 ∨ u j = -H)
    (hc : 2*(u c + phase s P c) = H ∨ 2*(u c + phase s P c) = -H) (F : Test) :
    |score (fixed s (e+u)) (applyAt c P S t F) -
      score (fixed s (e+Pi.single c (u c))) (applyAt c P S t F)| ≤
      Reduction.loss n S t 1 + Reduction.loss n S t B := by
  obtain ⟨r,hr,hx⟩ : ∃ r : R, (r = 1 ∨ r = -1) ∧ r*(2*(u c + phase s P c)) = H := by
    rcases hc with h|h
    · exact ⟨1,Or.inl rfl,by rw [h,one_mul]⟩
    exact ⟨-1,Or.inr rfl,by rw [h,neg_one_mul,neg_neg]⟩
  let a : Ys := fun j ↦ if j = c ∨ u j = 0 then 0 else r
  have h0 : (mag (0:R)).natAbs ≤ 1 := by
    simpa only [Nat.cast_zero] using (centeredRepr_natCast_natAbs_le («q» := q) 0).trans
      (by decide : 0 ≤ 1)
  have h1 : (mag (1:R)).natAbs ≤ 1 := by
    simpa using centeredRepr_natCast_natAbs_le («q» := q) 1
  refine remove c P S t B s e u _ a he (fun j ↦ ?_) (by simp) (fun j ↦ ?_) F
  · unfold a
    split
    · exact h0
    rcases hr with rfl|rfl
    · exact h1
    rwa [LatticeCrypto.centeredRepr_natAbs_neg]
  by_cases hj : j = c
  · simp [hj,a]
  rw [Pi.single_eq_of_ne hj]
  by_cases hz : u j = 0
  · simp [a,hz]
  rw [show a j = r from ite_eq_right (not_or.mpr ⟨hj,hz⟩),hx,(ho j hj).resolve_left hz,neg_add_cancel]

end

end FormalProof4FHE.LWE.GSWOneCircular.HalfMixer
