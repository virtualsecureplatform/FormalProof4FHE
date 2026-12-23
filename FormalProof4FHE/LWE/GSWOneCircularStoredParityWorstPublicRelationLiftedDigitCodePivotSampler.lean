import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotGame

/-! # Exact sampling of the fixed target by changing one row -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

def blank : Secret k := fun _ ↦ false

theorem blank_image (C : CType) : imageOf k C (blank k) = 0 := by
  funext j
  simp [imageOf,blank,binaryEmbed,vecMul,dotProduct]

def forceTarget (v : Y) (t : Secret k) (C : CType) :=
  plant k (blank k) t C - correction k (blank k) t v

theorem force_image (v : Y) (t : Secret k) (h : blank k ≠ t) (C : CType) :
    imageOf k (forceTarget k v t C) t = v := by
  have he := gap_sub k (blank k) t (plant k (blank k) t C) (correction k (blank k) t v)
  rw [gap_correction k _ _ h, gap, gap, plant_eq k _ _ h, blank_image,sub_self] at he
  exact neg_injective (by simpa only [zero_sub,forceTarget] using he)

theorem force_law (v : Y) (t : Secret k) (h : blank k ≠ t) (J : CType → ℝ) :
    expectation matrices (fun C ↦ J (forceTarget k v t C)) =
      Q * expectation matrices (fun C ↦ if imageOf k C t = v then J C else 0) := by
  let A := correction k (blank k) t v
  unfold forceTarget
  rw [plant_law k _ _ h (fun C ↦ J (C - correction k (blank k) t v))]
  apply congrArg (fun x : ℝ ↦ Q * x)
  apply mean_perm (Equiv.subRight A)
  intro C
  have he := gap_sub k (blank k) t C A
  rw [show gap k (blank k) t A = v from gap_correction k _ _ h v,gap,gap,
    blank_image,blank_image,zero_sub,zero_sub] at he
  have hi : imageOf k (C-A) t = imageOf k C t + v := by
    rw [← neg_inj,he]; abel
  change (if imageOf k C (blank k) = imageOf k C t then J (C-A) else 0) =
    if imageOf k (C-A) t = v then J (C-A) else 0
  simp [blank_image,hi,eq_comm]

noncomputable def forcedMean (v : Y) (J : Panel k) :=
  expectation secrets fun t ↦ if blank k = t then 0 else
    expectation matrices fun C ↦ J (forceTarget k v t C) t

theorem pivot_sampling (i : Fin D) (f : Guess k) :
    naturalRate k f (pivot i) = forcedMean k (pivot i) (responseAt k f (pivot i)) := by
  let _ : Fact (1 < modulus k) := ⟨by unfold modulus; exact one_lt_pow₀ (by decide) (by unfold scale; positivity)⟩
  have hn : (0 : Y) ≠ pivot i := by
    intro he
    simpa [pivot] using congrFun he i
  rw [naturalRate,swap matrices secrets,← expectation_const_mul,forcedMean]
  apply congrArg (expectation secrets)
  funext t
  by_cases he : blank k = t
  · subst t
    simp [blank_image,hn,expectation_const]
  rw [ite_eq_right he]
  exact (force_law k _ t he (fun C ↦ responseAt k f (pivot i) C t)).symm

theorem circular_iff_sampler (hl : Hard size) (i : ∀ j, Fin (size j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (forcedMean j (pivot (i j))
        (responseAt j (F j) (pivot (i j))))) := by
  simp_rw [circular_iff_pivot hl i,pivot_sampling]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
