import FormalProof4FHE.LWE.GSWOneCircularGroupReadersSecurity
import FormalProof4FHE.LWE.GSWOneCircularMaskExchangeRows

/-! # Fixing all responses and the exterior mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskSections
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
open TFHE.NoiseBounds
open SpareEvents (centeredAt)
open NativeSpread (finite_swap)
open NativePublic (run)
open NativeHints (record)
open InsideKey (assemble)
open MaskExchange (swap)
open FreshFactors (draw)
open Mini.Remix (atRoot smaller)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Resampling any selected mask rows in the fresh law -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Test" => HelperEntropy.Observation k → ℝ

local notation "Rows" => Finset (Fin (dimension k))

def retain (U : Rows) (s : Ks) : Ks := fun i ↦ if i ∈ U then s i else false

def mix (U : Rows) (A B : Mask) : Mask := fun i ↦ if i ∈ U then A i else B i

def fixed (U : Rows) (B : Mask) (X : Obs) : Obs := (mix k U X.1 B,X.2)

def exterior (U : Rows) (B : Mask) (s : Ks) : Y :=
  binaryEmbed (retain k Uᶜ s) ᵥ* B

theorem split (U : Rows) (s : Ks) (A B : Mask) :
    binaryEmbed s ᵥ* mix k U A B =
      binaryEmbed (retain k U s) ᵥ* A + exterior k U B s := by
  funext c
  simp only [Pi.add_apply,exterior,vecMul_apply,dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [mix,hi,retain,binaryEmbed]

theorem uniform (U : Rows) (g : Mask → ℝ) :
    (𝔼 B, 𝔼 A, g (mix k U A B)) = 𝔼 A, g A := by
  let τ := fun z : (Mask) × (Mask) ↦ (mix k U z.2 z.1,mix k U z.1 z.2)
  have hτ : Function.Involutive τ := by
    intro z
    apply Prod.ext <;> ext i c <;> by_cases hi : i ∈ U <;> simp [τ,mix,hi]
  have he := Fintype.expect_equiv (Equiv.ofBijective _ hτ.bijective)
    (fun z ↦ g (τ z).1) (fun z ↦ g z.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

theorem average (U : Rows) (s : Ks) (v : Y) (F : Test) :
    draw k s v F =
      𝔼 B, draw k (retain k U s) (v + exterior k U B s) (F ∘ fixed k U B) := by
  rw [FreshFactors.draw,← uniform k U]
  simp only [FreshFactors.draw,Function.comp_def,fixed,split,add_assoc]
  have he (e : Y) (B : Mask) : exterior k U B s + (e + v) = e + (v + exterior k U B s) := by abel
  simp only [he]

end

/-! ## Making every original response available before asking about a mask -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Finset (Fin (count k))
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Test" => HelperEntropy.Observation k → ℝ
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)

local notation "Pos" => Fin (dimension k)
local notation "Rows" => Finset (Fin (dimension k))

def display (U : Rows) (p : Pos) (B : Mask) (X : Obs) := swap k p (fixed k U B X)

theorem response (U : Rows) (p : Pos) (hp : p ∉ U) (B : Mask) (X : Obs) :
    (display k U p B X).2 = -B p := by simp [display,fixed,swap,mix,hp]

theorem outside (U : Rows) (p i : Pos) (hi : i ∉ U) (hne : i ≠ p) (B : Mask) (X : Obs) :
    (display k U p B X).1 i = B i := by simp [display,fixed,swap,mix,hi,hne]

theorem same (U : Rows) (p : Pos) (B : Mask) (C : Cols) {X Z : Obs} (he : FreshFactors.Same k C X Z) :
    FreshFactors.Same k C (display k U p B X) (display k U p B Z) := by
  intro c hc
  obtain ⟨h,h'⟩ := he c hc
  constructor
  · by_cases hp : p ∈ U <;> simp [display,fixed,swap,mix,hp,h']
  intro i
  by_cases hi : i ∈ U <;> by_cases hn : i = p <;>
    simp [display,fixed,swap,mix,hi,hn,h,h']

theorem exchange (p : Pos) (s : Ks) (hp : s p = true) (v : Y) (F : Test) :
    draw k s v (F ∘ swap k p) = draw k s v F := by
  rw [FreshFactors.draw,FreshFactors.draw,← finite_swap,← finite_swap]
  unfold expectation
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (_ * ·) ?_
  let E := Equiv.ofBijective _ (MaskExchange.permutation k p s hp (e+v))
  have ht := Fintype.expect_equiv E
    (fun A ↦ F (swap k p (MaskExchange.sample k s (e+v) A)))
    (fun A ↦ F (MaskExchange.sample k s (e+v) A))
    (fun A ↦ congrArg F (MaskExchange.exact_sample k p s hp (e+v) A))
  simpa only [Function.comp_def,MaskExchange.sample,add_assoc] using ht

theorem average_at (U : Rows) (p : Pos) (s : Ks) (hp : s p = true) (v : Y) (F : Raw) :
    mid s (0,v) F =
      𝔼 B, mid (retain k U s) (0,v + exterior k U B s) (F ∘ display k U p B) := by
  rw [← FreshFactors.ordinary k,← exchange k p s hp,average k U]
  exact Finset.expect_congr rfl fun B _ ↦ FreshFactors.ordinary k _ _ (F ∘ display k U p B)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskSections
