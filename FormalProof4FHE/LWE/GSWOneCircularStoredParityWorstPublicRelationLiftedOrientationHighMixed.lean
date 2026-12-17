import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationSubmatching

/-! # All high-order disjoint differences are negligible under binary-secret LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

variable {r : ℕ → ℕ} (p : Pairs (dimension k) (r k))
local notation "tailBits" => Bits (dimension k - r k - r k)

def pairLinks : Links (r := r) k :=
  fun i ↦ Sum.elim some (fun _ ↦ none) (p.extIndex.symm i)

def pairLabel (x : tailBits) := Restriction.join p.extIndex Bool (fun _ ↦ true,x)

theorem fill_eq (x : tailBits) (a : Bits (r k)) :
    p.fill x a = Restriction.join p.axes Bool
      (a,changeBits k (pairLinks k p) a (pairLabel k p x)) := by
  change Restriction.join p.axes Bool
    (a,Restriction.join p.extIndex Bool (fun i ↦ !(a i),x)) = _
  congr 2
  funext i
  obtain ⟨u,rfl⟩ := p.extIndex.surjective i
  cases u <;> simp [changeBits,pairLinks,pairLabel,Restriction.join]

theorem linked_slice (hl : Hard r) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → ∀ (E : LayoutAt r j)
        (J : Links (r := r) j) y t,
        (𝔼 a, difference j O (Restriction.join E Bool (a,changeBits j J a y)) t) ≤ δ j := by
  obtain ⟨ε,he,hu⟩ := uniform_menu P 1 hl
  refine ⟨fun j ↦ ε j + ε j,negligible_ofReal_add he he,?_⟩
  intro j O hO E J y t
  have hs : ShiftBound j E O ((1 : Polynomial ℕ).eval j) (ε j) :=
    fun X ↦ hu j O hO E (fun _ ↦ outer j E X)
  apply decision_slice j E O hs (fun a ↦ changeBits j J a y) (fun _ ↦ t)
  exact ⟨fun _ ↦ linear j E J y,fun _ ↦ bias j E y,fun _ ↦ t,fun _ ↦ ⟨0,by simp⟩,
    fun a ↦ ⟨parity_affine j E J y a,rfl⟩⟩

theorem matched_slice (hl : Hard r) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O →
        ∀ (q : Pairs (dimension j) (r j)) x t,
          (𝔼 a, difference j O (q.fill x a) t) ≤ δ j := by
  obtain ⟨δ,hd,hu⟩ := linked_slice hl P
  refine ⟨δ,hd,?_⟩
  intro j O hO q x t
  simp_rw [fill_eq j q]
  exact hu j O hO q.axes (pairLinks j q) (pairLabel j q x) t

theorem as_mean :
    centered k D = signedMean (fun s t ↦ observe k D s t - observe k D s (blank k)) := by
  funext σ
  simp only [centered,ordered_eq,zero_score,observe_blank,signedMean,
    Finset.expect_sub_distrib]

theorem high_mixed (hl : Hard r) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → ∀ m, r j ≤ m →
        Mixed m [] (centered j O) (δ j) := by
  obtain ⟨δ,hd,hu⟩ := matched_slice hl P
  refine ⟨δ,hd,?_⟩
  intro j O hO m hm
  rw [as_mean]
  apply Pairs.high_order
  intro q x t
  exact q.large hm (fun s ↦ difference j O s t) (δ j) (fun v z ↦ hu j O hO v z t) x

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
