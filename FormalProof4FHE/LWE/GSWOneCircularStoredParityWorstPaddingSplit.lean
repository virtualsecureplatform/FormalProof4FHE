import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingTable

/-! # Splitting one subset-sum output into all pool and checking masks -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

def needed (j m : ℕ) := m * count j + count j

def splitMasks (m : ℕ) :
    Recycle.Table vec (needed k m) ≃ ((Fin m → Pad k) × Pad k) where
  toFun A :=
    (fun i ↦ Recycle.rows (fun j ↦ A (Fin.castAdd M (finProdFinEquiv (i,j)))),
      Recycle.rows (fun j ↦ A (Fin.natAdd (m*M) j)))
  invFun u :=
    Fin.addCases (fun a ↦ Recycle.rows.symm (u.1 (finProdFinEquiv.symm a).1)
      (finProdFinEquiv.symm a).2) (Recycle.rows.symm u.2)
  left_inv A := by
    funext j
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) j
    · simp only [Fin.addCases_left,Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
    simp [Recycle.rows]
  right_inv u := by
    apply Prod.ext
    · funext i
      apply Recycle.rows.symm.injective
      funext j
      simp only [Equiv.symm_apply_apply,Fin.addCases_left]
    ext a j
    simp [Recycle.rows]

abbrev Taps (m : ℕ) := Recycle.Coins r₀ (needed k m)

def poolTap (c : Taps k m) (i : Fin m) : Recycle.Coins r₀ M :=
  fun j ↦ c (Fin.castAdd M (finProdFinEquiv (i,j)))

def checkTap (c : Taps k m) : Recycle.Coins r₀ M :=
  fun j ↦ c (Fin.natAdd (m*M) j)

theorem split_mix (c : Taps k m) (A : src) :
    splitMasks k m (Recycle.mix A c) =
      (fun i ↦ Recycle.rows (Recycle.mix A (poolTap k c i)),
       Recycle.rows (Recycle.mix A (checkTap k c))) := rfl

noncomputable def price (m : ℕ) :=
  Recycle.cost r₀ (needed k m) (Fintype.card vec)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
