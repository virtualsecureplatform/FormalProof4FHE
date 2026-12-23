import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothExchange

/-! # Joint hiding for every assignment off the random rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

open Disclosure.Selective (codeWires)
open Correction.Affine (Secret)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "J" => Fin (size k)
local notation "CType" => Matrix (Fin N) J R
local notation "Z" => BatchTranscript R (D) (n+2)
local notation "wires" => batch (modulus k) (D) (n+2) W
variable {m : ℕ}
local notation "Ext" => Matrix (Fin m) J R
variable (π : Fin (dimension k) ≃ Fin (n+1) ⊕ Fin m)

variable (a : Fin m) (u v : Fin m → Bool)
variable (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool)

theorem change_set {δ : ℝ} (he : uniformGap k n a d δ) (b : Bool) (T : Finset (Fin m))
    (ha : a ∉ T) (hu : ∀ i, i ∉ T → u i = v i) :
    |plantedValue k n π a u d b - plantedValue k n π a v d b| ≤ T.card * δ := by
  induction T using Finset.induction_on generalizing u with
  | empty =>
    have e : u = v := funext fun i ↦ hu i (by simp)
    simp [e]
  | @insert h T ht ih =>
    simp only [Finset.mem_insert,not_or] at ha
    have hs := change_ext k n π a h u b d he ha.1 (v h)
    have hi := ih (Function.update u h (v h)) ha.2 (by
      intro i hi
      by_cases hh : i = h
      · simp [hh]
      rw [Function.update_of_ne hh,hu i (by simp [hh,hi])])
    rw [Finset.card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add hs hi)

theorem change_all {δ : ℝ} (he : uniformGap k n a d δ) (b c : Bool) (ha : u a = v a) :
    |plantedValue k n π a u d b - plantedValue k n π a v d c| ≤ (N:ℝ) * δ := by
  have h := change_bit k n a d he π u b c
  have hp := (abs_nonneg _).trans h
  have hi := change_set k n π a u v d he c (Finset.univ.erase a) (by simp) (by
    intro i hi
    have : i = a := by simpa using hi
    exact this.symm ▸ ha)
  refine (abs_sub_le _ _ _).trans ((add_le_add h hi).trans ?_)
  rw [show δ + ((Finset.univ.erase a).card:ℝ)*δ = (1 + ((Finset.univ.erase a).card:ℝ)) * δ by rw [add_mul,one_mul]]
  apply mul_le_mul_of_nonneg_right _ hp
  have hm := Fintype.card_congr π
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hm
  have ht := Finset.card_le_univ (Finset.univ.erase a)
  rw [Fintype.card_fin] at ht
  exact_mod_cast (show 1 + (Finset.univ.erase a).card ≤ N by omega)

theorem joint_secure (hl : Hard shorter) (r : ℕ → ℕ) (hn : ∀ i, reserve i ≤ r i)
    (hu : ∀ i, r i + 1 ≤ dimension i) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (k m : ℕ) (π : Fin (dimension k) ≃ Fin (r k+1) ⊕ Fin m) (a : Fin m)
        (u v : Fin m → Bool) (b c : Bool)
        (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool),
        u a = v a → Builds (codeWires k) {d} (P.eval k) →
        |plantedValue k (r k) π a u d b - plantedValue k (r k) π a v d c| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := planted_secure hl r hn hu P
  refine ⟨fun i ↦ (dimension i : ℝ) * ε i,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hε Tangent.Clique.Direct.Flip.Original.size)
    intro i
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      Tangent.Clique.Direct.Flip.Original.size_eq]
  intro i m π a u v b c d ha hd
  exact change_all i (r i) π a u v d (fun ρ t ↦ h i m ρ a t d hd) b c ha

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
