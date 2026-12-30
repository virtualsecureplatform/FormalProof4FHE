import FormalProof4FHE.LWE.GSWOneCircularOffColumnInput

/-! # Absorbing arbitrary bounded multiples outside a selected column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OffColumn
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
open HalfMixer (shift)

/-! ## Absorb bounded multiples of the translated signal outside its own column -/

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
    (ha : a c = 0) (hu : ∀ j, u j + a j * (u c + phase s P c) = y j) :
    row c (off c (a+m)) z (e+u+phase s P) =
      row c (off c m) ((fun j ↦ a j * e c) + z) (e+y+phase s P) := by
  have he : off c (a+m) = a + off c m := by
    funext j
    by_cases hj : j = c <;> simp [off,hj,ha]
  rw [he]
  funext j
  simp only [SharedColumn.row,offset,Pi.add_apply,hc]
  linear_combination hu j

theorem remove (c : Col) (P : Tr) (S t A B : ℕ) (s : Ks) (e u y a : Ys)
    (he : (mag (e c)).natAbs ≤ B)
    (ha : ∀ j, (mag (a j)).natAbs ≤ A)
    (hc : y c = u c) (h0 : a c = 0)
    (hu : ∀ j, u j + a j * (u c + phase s P c) = y j) (F : Test) :
    |score (fixed s (e+u)) (applyAt c P S t F) -
      score (fixed s (e+y)) (applyAt c P S t F)| ≤
      Reduction.loss n S t A + Reduction.loss n S t (A*B) := by
  rw [translated,translated]
  have hz (j : Col) : (mag (a j * e c)).natAbs ≤ A*B :=
    (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (ha j) he)
  refine SampleMix.joint S t a (fun j ↦ a j * e c) A (A*B) ha hz
    (fun m z ↦ fixed s (row c (off c m) z (e+u+phase s P)) >>= shift (-P) F)
    (fun m z ↦ fixed s (row c (off c m) z (e+y+phase s P)) >>= shift (-P) F) ?_
  intro m z
  rw [move c s P e u y a m z hc h0 hu]

theorem erase (c : Col) (P : Tr) (S t A B : ℕ) (s : Ks) (e u : Ys)
    (he : (mag (e c)).natAbs ≤ B)
    (ho : ∀ j, j ≠ c → ∃ a : R, (mag a).natAbs ≤ A ∧ u j + a * (u c + phase s P c) = 0)
    (F : Test) :
    |score (fixed s (e+u)) (applyAt c P S t F) -
      score (fixed s (e+Pi.single c (u c))) (applyAt c P S t F)| ≤
      Reduction.loss n S t A + Reduction.loss n S t (A*B) := by
  have hs (j : Col) : ∃ a : R, (mag a).natAbs ≤ A ∧ (j = c → a = 0) ∧
      u j + a * (u c + phase s P c) = (Pi.single c (u c) : Ys) j := by
    by_cases h : j = c
    · refine ⟨0,?_,by simp,by simp [h]⟩
      simpa using (centeredRepr_natCast_natAbs_le («q» := q) 0).trans (Nat.zero_le A)
    obtain ⟨a,ha,heq⟩ := ho j h
    exact ⟨a,ha,by simp [h],by rwa [Pi.single_eq_of_ne h]⟩
  choose a ha h0 hu using hs
  exact remove c P S t A B s e u _ a he ha (by simp) (h0 c rfl) hu F

end

/-! ## A binary signal and arbitrary signed signals at two levels -/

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

theorem small (G x y : R) (hx : x = G ∨ x = -G)
    (hy : y = 0 ∨ y = G ∨ y = -G ∨ y = G+G ∨ y = -(G+G)) :
    ∃ a : R, (mag a).natAbs ≤ 2 ∧ y + a*x = 0 := by
  have h0 : (mag (0:R)).natAbs ≤ 2 := by
    simpa using (centeredRepr_natCast_natAbs_le («q» := q) 0).trans (by decide : 0 ≤ 2)
  have h1 : (mag (1:R)).natAbs ≤ 2 := by
    simpa using (centeredRepr_natCast_natAbs_le («q» := q) 1).trans (by decide : 1 ≤ 2)
  have h2 : (mag (2:R)).natAbs ≤ 2 := by
    simpa using centeredRepr_natCast_natAbs_le («q» := q) 2
  have ht : ∃ a : R, (mag a).natAbs ≤ 2 ∧ y + a*G = 0 := by
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,h0,by ring⟩
    · exact ⟨-1,by rwa [LatticeCrypto.centeredRepr_natAbs_neg],by ring⟩
    · exact ⟨1,h1,by ring⟩
    · exact ⟨-2,by rwa [LatticeCrypto.centeredRepr_natAbs_neg],by ring⟩
    exact ⟨2,h2,by ring⟩
  rcases hx with rfl|rfl
  · exact ht
  obtain ⟨a,ha,h⟩ := ht
  exact ⟨-a,by rwa [LatticeCrypto.centeredRepr_natAbs_neg],by rwa [neg_mul_neg]⟩

theorem signed (c : Col) (P : Tr) (S t B : ℕ) (s : Ks) (e u : Ys) (G : R)
    (he : (mag (e c)).natAbs ≤ B)
    (ho : ∀ j, j ≠ c → u j = 0 ∨ u j = G ∨ u j = -G ∨ u j = G+G ∨ u j = -(G+G))
    (hc : u c + phase s P c = G ∨ u c + phase s P c = -G) (F : Test) :
    |score (fixed s (e+u)) (applyAt c P S t F) -
      score (fixed s (e+Pi.single c (u c))) (applyAt c P S t F)| ≤
      Reduction.loss n S t 2 + Reduction.loss n S t (2*B) :=
  erase c P S t 2 B s e u he (fun j hj ↦ small _ _ _ hc (ho j hj)) F

end

end FormalProof4FHE.LWE.GSWOneCircular.OffColumn
