import FormalProof4FHE.LWE.GSWOneCircularAdaptiveSeedSecurity

/-! # Revealing exterior rows of the masks by wiring -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExteriorSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open IntervalCover.Circuit.Gates.Decode (unpack)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "S" => StoredParity.Circuit.wires k
local notation "adj" => IntervalDepth.observe k (noise k)
local notation "Mask" => PlantedMasks.Mask k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "trial" => LabeledProjection.raw k
local notation "read" => unpack (native k) (publicSamples k)

def restrict (H : Rows) (s : Ks) : Ks := fun i ↦ if i ∈ H then s i else false

def insert (H : Rows) (B A : Mask) : Mask :=
  Matrix.of (fun i j ↦ if i ∈ H then A i j else B i j)

def pin (H : Rows) (B : Mask) (x : view) : view :=
  save (insert k H B (read x).1,(read x).2)

def given (H : Rows) (B : Mask) (F : offer) : offer := F ∘ pin k H B

theorem wire (H : Rows) (B : Mask) :
    Builds S (pull (pin k H B) S) 0 := by
  let z := fun x ↦ (insert k H B (read x).1,(read x).2)
  have he : pull (pin k H B) S = pull z (batch q N M W) := by
    unfold StoredParity.Circuit.wires stored pull pin z
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  unfold pull batch
  rw [← Set.range_comp]
  have hc (a : Index N M W) : Builds S {bit a ∘ z} 0 := by
    rcases a with ⟨_|i,c,u⟩
    · apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
      refine ⟨_,⟨(none,c,u),rfl⟩,?_⟩
      simp only [Function.comp_def,z,bit,unpack]
    by_cases hi : i ∈ H
    · apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
      refine ⟨_,⟨(some i,c,u),rfl⟩,?_⟩
      simp only [Function.comp_def,z,bit,insert,of_apply,ite_eq_left hi,unpack]
    simp only [Function.comp_def,z,bit,insert,of_apply,ite_eq_right hi]
    exact .constant _ _
  simpa only [mul_zero] using! bank _ hc

theorem size (H : Rows) (B : Mask) {F : offer} {p : ℕ} (hf : Mixture S F p) :
    Mixture S (given k H B F) p := by
  simpa only [zero_add,pure_bind] using! IntervalCover.Circuit.randomized
    (pure () : ProbComp Unit) (fun _ ↦ pin k H B) F (fun _ ↦ wire k H B) hf

theorem select (H : Rows) (f : Mask → ℝ) :
    (𝔼 B, 𝔼 A, f (insert k H B A)) = 𝔼 A, f A := by
  let τ := fun z : Mask × Mask ↦ (insert k H z.1 z.2,insert k H z.2 z.1)
  have hi : Function.Involutive τ := by
    intro z
    apply Prod.ext <;> ext i c <;> by_cases h : i ∈ H <;> simp [τ,insert,h]
  have he := Fintype.expect_equiv (Equiv.ofBijective τ hi.bijective)
    (fun z ↦ f (τ z).1) (fun z ↦ f z.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa using he

def contribution (H : Rows) (s : Ks) (B : Mask) : Y := binaryEmbed (restrict k Hᶜ s) ᵥ* B

theorem split (H : Rows) (s : Ks) (B A : Mask) :
    binaryEmbed s ᵥ* insert k H B A =
      binaryEmbed (restrict k H s) ᵥ* A + contribution k H s B := by
  funext c
  simp only [contribution,Pi.add_apply,vecMul,dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ H <;> simp [binaryEmbed,restrict,insert,hi]

theorem condition (H : Rows) (F : offer) (s : Ks) (v : Y) :
    adj F s v = 𝔼 B, adj (given k H B F) (restrict k H s) (contribution k H s B + v) := by
  simp_rw [IntervalGrid.formula]
  rw [← select k H (IntervalGrid.trial k F s v)]
  refine Finset.expect_congr rfl fun B _ ↦ Finset.expect_congr rfl fun A _ ↦ ?_
  simp only [IntervalGrid.trial,given,Function.comp_def,pin,unpack,readView_storeTranscript,
    split,add_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.ExteriorSeed
