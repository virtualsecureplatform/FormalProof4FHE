import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPersistence

/-! # Explicit polynomial error and correction budgets -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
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
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

variable (J : Secret k → Finset (Secret k))
variable (Q : Polynomial ℕ)
variable (U : Secret k → Groups (dimension k))

theorem ball_record (hd : d ≤ D) : ballSize k d ≤ 2^charge k := by
  let encode := fun a : Fin D → Option (Fin N) ↦
    Finset.univ.filter (fun i : Fin N ↦ some i ∈ Set.range a)
  have hs : (Finset.univ.filter fun T : Groups N ↦ T.card ≤ d) ⊆
      Finset.univ.image encode := by
    intro T ht
    have hc : Fintype.card T ≤ Fintype.card (Fin D) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact (Finset.mem_filter.mp ht).2.trans hd
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hc
    let a := Function.extend b (fun i : T ↦ some i.val) (fun _ ↦ none)
    refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
    ext i
    simp only [encode,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      by_cases hj' : ∃ l, b l = j
      · obtain ⟨l,rfl⟩ := hj'
        rw [show a (b l) = some l.val from b.injective.extend_apply _ _ _] at hj
        rw [← Option.some.inj hj]
        exact l.property
      simp [a,hj'] at hj
    intro hi
    let l : T := ⟨i,hi⟩
    exact ⟨b l,b.injective.extend_apply _ _ _⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
    charge,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N) _

def blockChoices (t : Secret k) := (U t).powerset.image (guessAt t)

theorem choices_card : (blockChoices k U s).card = 2^(U s).card := by
  rw [blockChoices,Finset.card_image_of_injective _ (guessAt s).injective,Finset.card_powerset]

def needed (j : ℕ) := charge j + j + charge j

theorem needed_fits (hk : 31 ≤ k) : needed k ≤ N := by
  rw [needed,dimension_exact]
  have h := charge_bound k hk
  have : scale k ^ 4 ≤ scale k ^ 5 := Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
  omega

theorem choices_budget (hk : 3 ≤ k) (hd : d ≤ D) (hu : needed k ≤ (U s).card) :
    quota k * ballSize k d ≤ (blockChoices k U s).card := by
  have hq : quota k ≤ 2^(charge k+k) :=
    (Nat.le_mul_of_pos_right _ (by unfold scale; positivity)).trans (quota_saving k hk)
  rw [choices_card]
  refine (Nat.mul_le_mul hq (ball_record k d hd)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hu

theorem skew_eq (A : Table k) (e : Body k) (T : Groups N) :
    skewView k s A e (guessAt s T) =
      save (A,binaryEmbed s ᵥ* A + e +
        Tangent.Clique.Direct.signal (native k) (publicSamples k) s T) := by
  rw [skewView,Affine.mismatch]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
