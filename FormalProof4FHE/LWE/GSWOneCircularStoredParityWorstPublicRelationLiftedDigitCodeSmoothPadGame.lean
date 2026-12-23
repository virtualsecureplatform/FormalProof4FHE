import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothPad

/-! # A single-bit comparison against the uniform matrix -/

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

local notation "RowV" => Fin (size k) → R
local notation "mats" => ($ᵗ CType)
local notation "pads" => ($ᵗ (RowV))

variable (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool)

theorem translate_build (i : Fin N) (z : RowV) :
    Builds (codeWires k) (pull (restoreRow k z i) (codeWires k)) (rowBudget.eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have h (t : Fin N × J) :
      Has (codeWires k) W (fun C ↦ restoreRow k z i C t.1 t.2) (scaleCost W + adder W) := by
    have hc : Has (codeWires k) W (fun C ↦ C t.1 t.2) 0 := by
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨(t,u),rfl⟩
    simp only [restoreRow,Matrix.sub_apply,sub_eq_add_neg]
    exact (plus hq hc (constant (-(adjust k (blank k) i z t.1 t.2)))).budget (by omega)
  have hc := collect h
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  refine (hc.series (Builds.wires ?_)).budget ?_
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact Or.inr ⟨z,rfl⟩
  simp only [rowBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq,add_zero]
  exact le_rfl

noncomputable def plain := expectation mats fun C ↦ if d C then (1:ℝ) else 0

def designated := π.symm (.inl 0)

theorem pad_value (a : Fin m) (u : Fin m → Bool) (b : Bool) :
    (expectation pads fun z ↦ plantedValue k n π a u (d ∘ restoreRow k z (designated k n π)) b) =
      if b then plain k d else plantedValue k n π a u d b := by
  let F := fun C : CType ↦ if d C then (1:ℝ) else 0
  let i := designated k n π
  let j := π.symm (.inr a)
  let t := secretRows k n π u b
  have h (s : S) :
      (expectation pads fun z ↦ expectation mats fun C ↦ F (restoreRow k z i (plantRow k j (t s) C))) =
      if b then plain k d else expectation mats fun C ↦ F (plantRow k j (t s) C) := by
    rw [pad_law]
    have hi : t s i = b := by simp [t,i,designated,secretRows]
    rw [hi]
    rfl
  change (expectation pads fun z ↦ expectation mats fun C ↦ expectation ($ᵗ S) fun s ↦
    F (restoreRow k z i (plantRow k j (t s) C))) =
    if b then plain k d else expectation mats fun C ↦ expectation ($ᵗ S) fun s ↦ F (plantRow k j (t s) C)
  simp_rw [swap mats ($ᵗ S)]
  rw [swap pads ($ᵗ S)]
  simp_rw [h]
  split <;> simp_all only [ite_true,expectation_const]

theorem uniform_secure (hl : Hard shorter) (r : ℕ → ℕ) (hn : ∀ i, reserve i ≤ r i)
    (hu : ∀ i, r i + 1 ≤ dimension i) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (k m : ℕ) (π : Fin (dimension k) ≃ Fin (r k+1) ⊕ Fin m) (a : Fin m)
        (u : Fin m → Bool) (b : Bool)
        (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool),
        Builds (codeWires k) {d} (P.eval k) →
        |plantedValue k (r k) π a u d b - plain k d| ≤ ε k := by
  obtain ⟨δ,hδ,h⟩ := planted_secure hl r hn hu (rowBudget+P)
  refine ⟨_,negligible_ofReal_add hδ hδ,?_⟩
  intro i m π a u b d hd
  have ht (z : Fin (size i) → ZMod (modulus i)) :=
    hd.subst (restoreRow i z (designated i (r i) π))
  unfold pull at ht
  simp only [Set.image_singleton] at ht
  have hb (z : Fin (size i) → ZMod (modulus i)) :
      Builds (codeWires i) {d ∘ restoreRow i z (designated i (r i) π)} ((rowBudget+P).eval i) := by
    rw [Polynomial.eval_add]
    exact (translate_build i _ _).series (ht z)
  have hv := avg_close ($ᵗ (Fin (size i) → ZMod (modulus i)))
    (fun z ↦ h i m π a u _ (hb z))
  rw [pad_value,pad_value,ite_eq_left rfl,ite_eq_right (by decide : false ≠ true)] at hv
  refine (abs_sub_le _ (plantedValue i (r i) π a u d false) _).trans (add_le_add ?_ hv)
  cases b
  · rw [sub_self,abs_zero]
    exact (abs_nonneg _).trans hv
  rw [abs_sub_comm]
  exact h i m π a u d (hd.budget (by rw [Polynomial.eval_add]; exact Nat.le_add_left _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
