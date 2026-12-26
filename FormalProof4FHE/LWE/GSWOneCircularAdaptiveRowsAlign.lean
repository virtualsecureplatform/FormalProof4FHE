import FormalProof4FHE.LWE.GSWOneCircularOrderRankSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeSpanQueries
import FormalProof4FHE.LWE.GSWOneCircularOrientationRankSpectrum

/-! # Symmetry on a prescribed set of row positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveRows
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open OrderRank (label level pin anchor rows)
open NativeSpan (LocalOn LocalSum Radius nearSet near_budget)
open NativeAux (combined)

/-! ## Alignments preserving the values at specified positions -/

section

variable {n m q r : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "K" => Bits n
local notation "Point" => Finset (Fin n)

/-- An agreement on positions can be respected by the permutation
aligning two strings of equal weight. -/
theorem pinned (s x : K) (h : level s = level x) (J : Point)
    (ha : ∀ i ∈ J, s i = x i) :
    ∃ τ : Perm, (∀ i ∈ J, τ i = i) ∧ ∀ i, x (τ i) = s i := by
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨π,hπ⟩ := OrderRank.match_level s x h
    exact ⟨π,by simp,hπ⟩
  | @insert j J hj ih =>
    obtain ⟨π,hp,hπ⟩ := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    have he := ha j (Finset.mem_insert_self _ _)
    refine ⟨π.trans (Equiv.swap (π j) j),?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Equiv.swap_apply_left _ _
      have hn : i ≠ j := by rintro rfl; contradiction
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (π.injective.ne hn)
        (by rw [hp i hi]; exact hn),hp i hi]
    intro i
    rw [Equiv.trans_apply]
    by_cases h₁ : π i = π j
    · rw [h₁,Equiv.swap_apply_left,he.symm,π.injective h₁]
    by_cases h₂ : π i = j
    · rw [h₂,Equiv.swap_apply_right,hπ,he,← h₂,hπ]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,hπ]

abbrev Stable (s : K) (p : Idx) :=
  { σ : Equiv.Perm (Fin n) // σ p = p ∧ ∀ i, s (σ i) = s i }

instance stableNonempty (s : K) (p : Idx) : Nonempty (Stable s p) :=
  ⟨⟨Equiv.refl _,rfl,fun _ ↦ rfl⟩⟩

def translate (s : K) (p : Idx) (a b : Stable s p) : Stable s p :=
  ⟨b.val.trans a.val,by simp only [Equiv.trans_apply,b.property.1,a.property.1],
    fun i ↦ (a.property.2 _).trans (b.property.2 i)⟩

theorem translate_inj (s : K) (p : Idx) (a : Stable s p) :
    Function.Injective (translate s p a) := by
  intro b c h
  apply Subtype.ext
  exact Equiv.ext fun i ↦ a.val.injective
    (congrArg (fun u : Stable s p ↦ u.val i) h)

end

/-! ## Averaging over the orders compatible with one assignment -/

section

variable {n m q r : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "K" => Bits n
local notation "PermVal" => Equiv.Perm (Fin n) → ℝ
local notation "Point" => Finset (Fin n)

/-- The test depends on the destinations of the source rows in T. -/
def Sources (T : Point) (F : PermVal) :=
  ∀ π τ, (∀ i ∈ T, π.symm i = τ.symm i) → F π = F τ

noncomputable def sym (s : K) (p : Idx) (F : PermVal) (π : Perm) :=
  𝔼 b : Stable s p, F (b.val.trans π)

theorem transfer (s x y : K) (p : Idx) (π ρ : Perm)
    (hπ : ∀ i, x (π i) = s i) (hρ : ∀ i, y (ρ i) = s i)
    (hp : π p = p) (hr : ρ p = p)
    (T : Point) (ha : ∀ i ∈ T, x i = y i) (hw : level x = level y) :
    ∃ a : Stable s p, ∀ i ∈ T, a.val (π.symm i) = ρ.symm i := by
  have he : ∀ i ∈ insert p T, x i = y i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simpa only [hp,hr] using (hπ i).trans (hρ i).symm
    exact ha i hi
  obtain ⟨τ,ht,ht'⟩ := pinned x y hw _ he
  have hτ : τ p = p := ht p (Finset.mem_insert_self _ _)
  refine ⟨⟨(π.trans τ).trans ρ.symm,?_,?_⟩,?_⟩
  · simp only [Equiv.trans_apply,hp,hτ,ρ.symm_apply_eq,hr]
  · intro i
    rw [Equiv.trans_apply,← hρ,ρ.apply_symm_apply,Equiv.trans_apply,ht',hπ]
  intro i hi
  change ρ.symm (τ (π (π.symm i))) = ρ.symm i
  rw [π.apply_symm_apply,ht i (Finset.mem_insert_of_mem hi)]

theorem constant_on (s x y : K) (p : Idx) (π ρ : Perm)
    (hπ : ∀ i, x (π i) = s i) (hρ : ∀ i, y (ρ i) = s i)
    (hp : π p = p) (hr : ρ p = p)
    (T : Point) (ha : ∀ i ∈ T, x i = y i) (hw : level x = level y)
    (F : PermVal) (hf : Sources T F) :
    sym s p F π = sym s p F ρ := by
  obtain ⟨a,he⟩ := transfer s x y p π ρ hπ hρ hp hr T ha hw
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (translate_inj s p a))
  refine Fintype.expect_equiv e _ _ fun b ↦ hf _ _ (fun i hi ↦ ?_)
  change b.val.symm (π.symm i) = b.val.symm (a.val.symm (ρ.symm i))
  rw [← he i hi,Equiv.symm_apply_apply]

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveRows
