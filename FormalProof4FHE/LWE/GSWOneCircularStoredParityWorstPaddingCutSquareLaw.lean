import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareObstruction

/-! # Opening a random side of one block -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {k : ℕ}
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

local notation "Arm" => (SideKey) × (Packet)
local notation "Witness" => (SubKey) × (Err)
variable {i : {j : Edge k // live k l j}}

noncomputable def witness (l : ℕ) :=
  (do
    let s ← $ᵗ (Fin (sideDim l) → Bool)
    let e ← ProbComp.sampleIID (count l) (narrow l)
    return (s,e) : ProbComp _)

theorem witness_mean (G : (Witness) → ℝ) :
    expectation (witness l) G = 𝔼 s, expectation thin (fun e ↦ G (s,e)) := by
  simp only [witness,Span.bind_E,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

noncomputable def fork (G : (Arm) → ℝ) :=
  expectation (witness l) fun x ↦ expectation (witness l) fun y ↦
    𝔼 A, 𝔼 a, G (arm A x y a)

noncomputable def clean (G : (Arm) → ℝ) :=
  𝔼 s, expectation thin (fun e ↦ 𝔼 A, G (normal s A e))

noncomputable def realMean (f : Sub → ℝ) :=
  expectation (witness l) fun y ↦ 𝔼 A, f (A,small A y.1 y.2)

theorem fork_eq (G : (Arm) → ℝ) :
    fork G = 𝔼 a, expectation (witness l) (fun x ↦ realMean (G ∘ inject a x.1 x.2)) := by
  have he (x y : Witness) : (𝔼 A, 𝔼 a, G (arm A x y a)) =
      𝔼 a, 𝔼 A, G (arm A x y a) := by rw [Finset.expect_comm]
  simp only [fork,he,exchange,realMean]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro A _
  cases a
  · rfl
  exact swap _ _ (fun x y ↦ G (arm A x y true))

theorem side_mean {α : Type} [Fintype α] (G : (Side → α) → ℝ) :
    (𝔼 s, G s) = 𝔼 a, 𝔼 t, G (cons a t) := by
  have he := Fintype.expect_equiv (splitSide (l := l) (α := α))
    (fun p ↦ G (cons p.1 p.2)) G (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product] at he
  exact he.symm

theorem clean_eq (G : (Arm) → ℝ) :
    clean G = 𝔼 a, expectation (witness l) (fun x ↦ 𝔼 Y, G (inject a x.1 x.2 Y)) := by
  rw [clean,side_mean]
  apply Finset.expect_congr rfl
  intro a _
  rw [witness_mean]
  apply Finset.expect_congr rfl
  intro s _
  apply congrArg (expectation _)
  funext e
  rw [side_mean,← Finset.univ_product_univ,Finset.expect_product]
  symm
  let perm := fun A : SubRows ↦ if a then Equiv.subRight (small A s e)
    else Equiv.subLeft (small A s e)
  have ht : ∀ A : SubRows, (𝔼 c, G (inject a s e (A,c))) =
      𝔼 z, G (normal (cons a s) (cons z A) e) := by
    intro A
    refine Fintype.expect_equiv (perm A) _ _ ?_
    intro c
    cases a <;> simp [inject,normal,packet,perm,signal_cons]
  simp_rw [ht]
  rw [Finset.expect_comm]
  rfl

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
