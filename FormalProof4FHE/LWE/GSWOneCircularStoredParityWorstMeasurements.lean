import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstKernelBasis

/-! # Adaptive linear measurements of every mask column -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)


variable (k : ℕ) {T : Type} (read : Batch k → T)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)



abbrev Plan (j r : ℕ) :=
  Fin (count j) → Fin r → Fin (dimension j) → ZMod (modulus j)

variable {r : ℕ} (W : T → Plan k r)

def invisible (P : Plan k r) (Z : Table k) : Prop :=
  ∀ j l, P j l ⬝ᵥ (fun i ↦ Z i j) = 0

/-- The kernel of the measurements along a path preserves membership in its leaf. -/
def measured : Prop :=
  ∀ t (Z : Table k), invisible k (W t) Z →
    ∀ A y, read (A + Z,y) = t ↔ read (A,y) = t

def bad (P : Plan k r) (s : Secret k) : Prop :=
  ∃ j, deficient (P j) s

theorem bad_count (P : Plan k r) :
    (Finset.univ.filter (bad k P)).card ≤ M * 2^r := by
  let U := fun j ↦ Finset.univ.filter (deficient (P j))
  have hh : Finset.univ.filter (bad k P) ⊆ Finset.univ.biUnion U := by
    intro s hs
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine (Finset.card_le_card hh).trans (Finset.card_biUnion_le.trans ?_)
  have hq : ∃ d, modulus k = 2^d := by unfold modulus; exact ⟨_,rfl⟩
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ deficient_card hq (P j)))

theorem absorb (P : Plan k r) (s : Secret k) (h : ¬bad k P s) (b : Body k) :
    ∃ Z : Table k, binaryEmbed s ᵥ* Z = b ∧ invisible k P Z ∧
      ∀ j, b j = 0 → ∀ i, Z i j = 0 := by
  choose z hz hu using fun j ↦ not_not.mp (show ¬ deficient (P j) s from
    fun hh ↦ h ⟨j,hh⟩)
  let c := fun j ↦ b j * (binaryEmbed s ⬝ᵥ z j)⁻¹
  let Z : Table k := Matrix.of fun i j ↦ (c j • z j) i
  refine ⟨Z,?_,?_,?_⟩
  · funext j
    change binaryEmbed s ⬝ᵥ (c j • z j) = b j
    rw [dotProduct_smul,smul_eq_mul]
    unfold c
    rw [mul_assoc,ZMod.inv_mul_of_unit _ (hu j),mul_one]
  · intro j l
    change P j l ⬝ᵥ (c j • z j) = 0
    rw [dotProduct_smul,hz,smul_zero]
  intro j hj i
  simp [Z,c,hj]

theorem measured_free (hm : measured k read W) (s : Secret k) (t : T)
    (h : ¬bad k (W t) s) : free k read s t := by
  intro b
  obtain ⟨Z,hz,hi,_⟩ := absorb k _ s h b
  exact ⟨Z,hz,hm t Z hi⟩

theorem measured_card (hm : measured k read W) (t : T) :
    (exceptions k read t).card ≤ M * 2^r := by
  refine le_trans (Finset.card_le_card ?_) (bad_count k (W t))
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,not_not.mp fun h ↦
    (Finset.mem_filter.mp hs).2 (measured_free k read W hm s t h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
