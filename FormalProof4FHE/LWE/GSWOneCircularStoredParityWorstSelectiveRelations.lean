import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveHarvest

/-! # Short relations between recoverable secrets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "V" => Fin D → R

variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j)



def delta (s t : Secret k) : Fin N → R := binaryEmbed t - binaryEmbed s

theorem delta_injective (s : Secret k) : Function.Injective (delta k s) := by
  have hm : 1 < modulus k := by
    unfold modulus
    exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
  let _ : Nontrivial R := ZMod.nontrivial_iff.mpr hm.ne'
  intro t u h
  have he := sub_left_inj.mp h
  funext i
  have hi := congrFun he i
  cases ht : t i <;> cases hu : u i <;> simp_all [binaryEmbed]

theorem member_iff {X Y : Type} [Fintype X] (c : X → Y) (p : X → ℝ)
    (ε : ℝ) (y : Y) (a : X) : a ∈ members c p ε y ↔ c a = y ∧ ε ≤ p a := by
  simp [members]

theorem alternatives (H : HType) (C : CType) (E : AType) (x : Body k)
    (s : Secret k) (ε : ℝ) (m : ℕ)
    (hc : crowded (code k tag C) (chanceAt k I f tag P out H C E x) ε m s) :
    ∃ T : Finset (Secret k), m ≤ T.card + 1 ∧ ∀ t ∈ T,
      tag t = tag s ∧ ε ≤ score k (advice k I f P out H C E x (code k tag C s)) t ∧
      delta k s t ≠ 0 ∧ delta k s t ᵥ* C = 0 ∧
      ∀ i, delta k s t i = -1 ∨ delta k s t i = 0 ∨ delta k s t i = 1 := by
  let A := members (code k tag C) (chanceAt k I f tag P out H C E x) ε (code k tag C s)
  have hs : s ∈ A := (member_iff _ _ _ _ _).mpr ⟨rfl,hc.1⟩
  refine ⟨A.erase s,?_,?_⟩
  · rw [Finset.card_erase_add_one hs]
    exact hc.2
  intro t ht'
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht'
  obtain ⟨he,hp⟩ := (member_iff _ _ _ _ _).mp hm
  unfold chanceAt at hp
  rw [he] at hp
  refine ⟨congrArg Prod.snd he,hp,?_,?_,?_⟩
  · intro hz
    exact hne (delta_injective k s (hz.trans (by simp [delta])))
  · rw [delta,sub_vecMul]
    exact sub_eq_zero.mpr (congrArg Prod.fst he)
  intro i
  cases ht : t i <;> cases hs' : s i <;> simp [delta,binaryEmbed,ht,hs']

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
