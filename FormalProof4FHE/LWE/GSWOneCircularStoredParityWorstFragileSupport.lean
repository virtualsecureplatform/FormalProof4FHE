import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileOffset

/-! # Products preserved by agreement on a vertex cover -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


open GSWQuadraticPreimageGSW
local notation "Idx" => Fin (prime k ^ 2)

def edges (T : Finset (Fin M)) (i : Idx) :=
  (pairs k T).filter fun p ↦ p.card = 2 ∧ p ⊆ Lines.line (fits_grid k) i

def covers (T : Finset (Fin M)) (i : Idx) (U : Finset (Fin N)) :=
  ∀ p ∈ edges k T i, ∃ u ∈ p, u ∈ U

theorem restricted_eq (s : Secret k) (u : Fin N) :
    restricted k e s u = if Avoid.inside e u then binaryEmbed s u else 0 := by
  obtain ⟨j,rfl⟩ := e.surjective u
  cases j <;> simp [restricted,Restriction.hidden,Restriction.join,Avoid.inside,binaryEmbed]

theorem support_pair (i : Idx) (a s : Secret k) (j : Fin M)
    (hn : residual k (grid k i) a s j ≠ 0) :
    Avoid.touches (grid k i) g PP j = true ∧ ∀ u ∈ pairAt k j, s u ≠ a u := by
  let E := grid k i
  let z := restricted k E s - restricted k E a
  have hit (u : Fin N) (h : z u ≠ 0) : Avoid.inside E u = true ∧ s u ≠ a u := by
    simp only [z,Pi.sub_apply,restricted_eq,binaryEmbed] at h
    cases hu : Avoid.inside E u <;> cases hs : s u <;> cases ha : a u <;> simp [hu,hs,ha] at h ⊢
  change Layout.cross g N PP z j ≠ 0 at hn
  revert hn
  refine Fin.addCases (m := PP) (n := columns g N) (fun _ ↦ ?_) (fun c ↦ ?_) j
  · simp [Layout.cross]
  simp only [Layout.cross,Avoid.touches,pairAt,Fin.addCases_right]
  cases hc : (fullLayout g N).coordinate c with
  | none => simp [quadratic_eq_zero_of_body g c hc]
  | some v =>
    by_cases hj : v = encryptedIndex g c
    · subst v
      simp [quadratic_eq_zero_of_diagonal g c hc]
    intro h
    have hu : z (encryptedIndex g c) ≠ 0 := by
      intro hz
      apply h
      simp [quadratic,hc,hj,dotProduct,mulVec,mul_ite,hz]
    have hv : z v ≠ 0 := by
      intro hz
      apply h
      simp [quadratic,hc,hj,dotProduct,mulVec,hz]
    simp only [hj,ite_false,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨hj,(hit _ hu).1⟩,(hit _ hv).1⟩,?_⟩
    simp [(hit _ hv).2,(hit _ hu).2]

theorem preserve (T : Finset (Fin M)) (i : Idx) (U : Finset (Fin N))
    (hc : covers k T i U) (a s : Secret k) (ha : ∀ u ∈ U, a u = s u)
    (j : Fin M) (hj : j ∈ T) : residual k (grid k i) a s j = 0 := by
  by_contra hn
  obtain ⟨h,hne⟩ := support_pair k i a s j hn
  have ht := touched_pair k i j h
  have hp : pairAt k j ∈ pairs k T := by
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
    intro hz
    have := ht.1
    simp [hz] at this
  obtain ⟨u,hu,hu'⟩ := hc _ (Finset.mem_filter.mpr ⟨hp,ht⟩)
  exact hne u hu (ha u hu').symm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
