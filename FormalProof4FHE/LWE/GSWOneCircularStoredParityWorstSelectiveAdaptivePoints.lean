import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdaptiveSecurity

/-! # Reading all but k adaptive coordinates of each control mask -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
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

open scoped Classical
open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "I" => publicOnly k
local notation "ε" => (1/2:ℝ)^k
local notation "code" => (fun (C : CType) (s : Secret k) ↦ (binaryEmbed s ᵥ* C))


theorem menu_space (hk : 3 ≤ k) : N ^ k ≤ 2^(scale k ^ 5 - k) := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have h : N ≤ 2^(1 + scale k * 5) := by
    rw [hn,pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  refine (Nat.pow_le_pow_left h k).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_sub_of_add_le
  have ht : 4 ≤ scale k := by unfold scale; omega
  have hc := Nat.pow_le_pow_left ht 3
  have hl : k ≤ scale k := by unfold scale; omega
  nlinarith [Nat.mul_le_mul_right (scale k ^ 2) hc, Nat.mul_le_mul_left (scale k) hl]

abbrev Locations (j : ℕ) := Fin (count j) → Fin (dimension j - j) ↪ Fin (dimension j)

noncomputable def probes (p : Locations k) : Plan k (N-k) :=
  fun j l ↦ Pi.single (p j l) 1

variable {T : Type} [Fintype T] (p : T → Locations k)

theorem point_menu (hk : 3 ≤ k) : Menu k (fun t ↦ probes k (p t)) := by
  intro j
  let pool := (Finset.univ : Finset (Fin N)).powersetCard k
  let fail := fun S : Finset (Fin N) ↦ Finset.univ.filter fun s : Secret k ↦
    ¬ ∃ z : Fin N → R, (∀ i, i ∉ S → z i = 0) ∧ IsUnit (binaryEmbed s ⬝ᵥ z)
  refine le_trans (b := (pool.image fail).card) (Finset.card_le_card ?_) ?_
  · intro a ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    let seen := Finset.univ.image (p t j)
    refine Finset.mem_image.mpr ⟨seenᶜ,?_,?_⟩
    · have h := (room k).1
      rw [Finset.mem_powersetCard,Finset.card_compl,Fintype.card_fin]
      unfold seen
      rw [Finset.card_image_of_injective _ (p t j).injective,Finset.card_univ,Fintype.card_fin]
      exact ⟨Finset.subset_univ _,by omega⟩
    ext s
    simp [fail,seen,blocked,deficient,probes,single_dotProduct]
  refine Finset.card_image_le.trans ?_
  simp only [pool,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  exact (Nat.choose_le_pow _ _).trans (menu_space k hk)

/-- Membership in a transcript leaf depends only on the public key, the bodies
and the listed control coordinates. Each list may depend on the leaf. -/
def pointRead (read : Batch k → T) : Prop :=
  ∀ t (Y : AType), (∀ j l, Y (p t j l) j = 0) → (∀ j, I j = true → ∀ i, Y i j = 0) →
    ∀ A y, read (A + Y,y) = t ↔ read (A,y) = t

theorem point_secure (hl : Hard size) {U : ℕ → Type} [∀ j, Fintype (U j)]
    (obs : ∀ j, Batch j → U j) (loc : ∀ j, U j → Locations j)
    (decode : ∀ j, U j → Secret j)
    (hp : ∀ j, pointRead j (loc j) (obs j))
    (B : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (hg : ∀ j X, F j (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) =
      decode j (obs j X)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine public_secure (fun j ↦ dimension j - j) obs (fun j t ↦ probes j (loc j t))
    decode ?_ B F hf hg hl ?_ ?_
  · intro j t Y hy
    exact hp j t Y (fun i l ↦ by simpa [probes,single_dotProduct] using hy i l)
  · filter_upwards with j
    have h := (room j).1
    omega
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact point_menu j (loc j) hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
