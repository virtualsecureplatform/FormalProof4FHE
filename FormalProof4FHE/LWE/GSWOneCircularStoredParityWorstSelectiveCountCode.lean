import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountTransfer

/-! # Counting the exact integer measurements used by binary compression -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open scoped Classical
open Correction.Affine.Rigidity.Public (swap)

variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j)

local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)



abbrev Seed (j : ℕ) := Fin (dimension j) → Fin (size j) → Bool
abbrev Record (j : ℕ) := Fin (size j) → Fin (dimension j+1)

def counts (C : Seed k) (s : Secret k) : Record k := fun j ↦
  ⟨(Finset.univ.filter fun i ↦ s i = true ∧ C i j = true).card,
    Nat.lt_succ_of_le (by simpa using
      (Finset.univ.filter fun i ↦ s i = true ∧ C i j = true).card_le_univ)⟩

def liftRecord (u : Record k) : V := fun j ↦ (u j).val

theorem counts_eq (C : Seed k) (s : Secret k) :
    binaryEmbed s ᵥ* embedRows k C = liftRecord k (counts k C s) := by
  funext j
  simp only [liftRecord,counts,vecMul,dotProduct,embedRows,Matrix.of_apply]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> cases hc : C i j <;> simp [binaryEmbed,hs,hc]

def charge := size k * (Nat.log 2 N + 1)

theorem record_card : Fintype.card (Record k) ≤ 2^(charge k) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,charge,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N) _

def assemble (H : HType) (C : Seed k) (E : AType) (x : Body k) (u : Record k × U) :=
  advice k I f P out H (embedRows k C) E x (liftRecord k u.1,u.2)

noncomputable def countGame :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun x ↦ expectation ($ᵗ Secret k) fun s ↦
      score k (assemble k I f P out H C E x (counts k C s,tag s)) s

include ht in
theorem count_law : compressedRate k I f (slope k I tag P) = countGame k I f tag P out := by
  unfold compressedRate compressed countGame
  simp only [Correction.Affine.Lossy.check,PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,
    ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext C
  apply congrArg (expectation _)
  funext E
  rw [swap ($ᵗ AType) ($ᵗ Secret k),swap err ($ᵗ Secret k)]
  apply congrArg (expectation _)
  funext s
  simp only [assemble,← counts_eq]
  exact fixed_score k I f tag P out ht H (embedRows k C) E s

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
