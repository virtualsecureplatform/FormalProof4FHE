import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothRead

/-! # An arbitrary designated bit in the planted kernel experiment -/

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

variable (a : Fin m) (u : Fin m → Bool)
variable (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool)

noncomputable def plantedValue (b : Bool) :=
  expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ S) fun s ↦
    if d (plantRow k (π.symm (.inr a)) (secretRows k n π u b s) C) then (1:ℝ) else 0

noncomputable def fromSum (B₀ : Ext) : Observer k n :=
  fun x v ↦ d (reconstruct k n π (π.symm (.inr a)) B₀ (B₀ a - binaryEmbed u ᵥ* B₀)
    (packInput k n x v))

theorem exact_game (b : Bool) :
    plantedValue k n π a u d b =
      expectation ($ᵗ Ext) fun B₀ ↦ value k n (fromSum k n π a u d B₀) b := by
  unfold plantedValue
  rw [uniform_rows k n π]
  simp only [value,fromSum,reconstruct_eq]

theorem fromSum_size (B₀ : Ext) (P : Polynomial ℕ)
    (hd : Builds (codeWires k) {d} (P.eval k)) :
    readsSum k n (fromSum k n π a u d B₀) ((rowBudget+P).eval k) := by
  let r := reconstruct k n π (π.symm (.inr a)) B₀ (B₀ a - binaryEmbed u ᵥ* B₀)
  refine ⟨d ∘ r,?_,fun _ _ ↦ rfl⟩
  have h := hd.subst r
  unfold pull at h
  rw [Set.image_singleton] at h
  rw [Polynomial.eval_add]
  exact (read_matrix k n π _ _ _).series h

theorem planted_transfer (hn : reserve k ≤ n) (hu : n+1 ≤ N) (P : Polynomial ℕ) :
    ∃ g : Input shorter k → Bool,
      Builds (inputs shorter k) {g} ((testCost (rowBudget+P)).eval k) ∧
      ∀ {m : ℕ} (π : Fin N ≃ Fin (n+1) ⊕ Fin m) (a : Fin m) (u : Fin m → Bool)
        (d : CType → Bool), Builds (codeWires k) {d} (P.eval k) →
        |plantedValue k n π a u d false - plantedValue k n π a u d true| ≤
          costL g + (slack k + costL g) := by
  obtain ⟨g,hg,he⟩ := transfer k n hu (rowBudget+P)
  refine ⟨g,hg,?_⟩
  intro m π a u d hd
  rw [exact_game,exact_game]
  apply avg_close
  intro B₀
  have h := he _ (fromSum_size k n π a u d B₀ P hd)
  have h0 := h false
  rw [abs_sub_comm] at h0
  have hr := real_close k n hn ((Nat.le_succ n).trans hu) (fromSum k n π a u d B₀)
  exact (abs_sub_le _ _ _).trans (add_le_add h0
    ((abs_sub_le _ _ _).trans (add_le_add hr (h true))))

theorem planted_secure (hl : Hard shorter) (r : ℕ → ℕ) (hn : ∀ i, reserve i ≤ r i)
    (hu : ∀ i, r i + 1 ≤ dimension i) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (k m : ℕ) (π : Fin (dimension k) ≃ Fin (r k+1) ⊕ Fin m) (a : Fin m)
        (u : Fin m → Bool) (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool),
        Builds (codeWires k) {d} (P.eval k) →
        |plantedValue k (r k) π a u d false - plantedValue k (r k) π a u d true| ≤ ε k := by
  choose g hg he using fun i ↦ planted_transfer i (r i) (hn i) (hu i) P
  have hh := hl (testCost (rowBudget+P)) g hg
  exact ⟨_,negligible_ofReal_add hh (negligible_ofReal_add slack_negligible hh),
    fun i _ ↦ he i⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
