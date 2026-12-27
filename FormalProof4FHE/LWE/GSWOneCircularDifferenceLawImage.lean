import FormalProof4FHE.LWE.GSWOneCircularDifferenceLawPolar

/-! # Simulating differences at one common uniform mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DifferenceLaw
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open NativeDouble (noise)

/-! ## Affine simulation of the response difference and its uniform branch -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

def response (s r : K) (A : Mask) : Body :=
  binaryEmbed s ᵥ* A - binaryEmbed r ᵥ* A + (Q s - Q r)

def adjust (u : Vec) (v e g : Body) : Body :=
  u ᵥ* shift k u - value k u + bits k v - g + e

def image (u : Vec) (v e g : Body) (X : Obs) : Obs :=
  (X.1 - shift k u, X.2 + X.2 + (-u) ᵥ* X.1 + adjust k u v e g)

theorem formula (s r : K) (A : Mask) (f v e g : Body) :
    let u := total k s r
    let L := A + shift k u
    image k u v e g (L,binaryEmbed s ᵥ* L + f) =
      (A,response k s r A + discrepancy k s u v f + e - g) := by
  dsimp only [image]
  rw [add_sub_cancel_right]
  refine Prod.ext rfl ?_
  dsimp only
  rw [response,signal k s r,divide,discrepancy,adjust]
  simp only [vecMul_add,neg_vecMul,total,add_vecMul]
  abel

/-- Restore the missing low bit on the uniform branch, without inverting two. -/
theorem rounding (z : Body) (F : (Body) → ℝ) :
    (𝔼 y, 𝔼 v, F (y+y+z+bits k v)) = 𝔼 w, F w := by
  calc
    _ = 𝔼 y, 𝔼 v, F (y+y+z+v) := by
      rw [Finset.expect_comm,Finset.expect_comm (f := fun y v ↦ F (y+y+z+v))]
      refine Finset.expect_congr rfl fun v _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.subRight (halves k v)) _ _ fun y ↦ ?_
      apply congrArg F
      change y + y + z + bits k v = y - halves k v + (y - halves k v) + z + v
      conv_rhs => rhs; rw [← split k v]
      abel
    _ = _ := by
      conv_rhs => rw [← Finset.expect_const (ι := (Body)) Finset.univ_nonempty (𝔼 w, F w)]
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      exact Fintype.expect_equiv (Equiv.addLeft (y+y+z)) _ _ fun _ ↦ rfl

theorem ideal_image (u : Vec) (e g : Body) (F : Obs → ℝ) :
    (𝔼 X, 𝔼 v, F (image k u v e g X)) = 𝔼 X, F X := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  refine Fintype.expect_equiv (Equiv.subRight (shift k u)) _ _ fun A ↦ ?_
  let z := (-u) ᵥ* A + (u ᵥ* shift k u - value k u - g + e)
  refine Eq.trans ?_ (rounding k z fun w ↦ F (A-shift k u,w))
  refine Finset.expect_congr rfl fun y _ ↦ Finset.expect_congr rfl fun v _ ↦ ?_
  apply congrArg F
  refine Prod.ext rfl ?_
  dsimp only [image,adjust,z]
  abel

end

/-! ## Absorbing both the inner noise and rounding into a fresh error -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "K" => Bits (dimension k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "thin" => ProbComp.sampleIID (count k) (noise k)
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "real" => Tangent.Twin.fixed (noise k) (count k)

def simulator (F : Check) (u : Vec) (X : Obs) : ProbComp Bool := do
  let v ← $ᵗ (Body)
  let g ← tape
  let e ← tape
  F (image k u v e g X)

/-- Independent binary secrets and fresh errors, sharing one complete mask matrix. -/
def freshPair (s r : K) : ProbComp Obs := do
  let A ← $ᵗ Mask
  let g ← tape
  let e ← tape
  return (A,response k s r A + e - g)

noncomputable def loss := Reduction.loss M (wideRadius k) (retries k) (cost k)

theorem fair (F : Check) (u : Vec) :
    score unif (simulator k F u) = score unif F := by
  simp only [score,simulator,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,← HelperEntropy.exchange]
  simp only [ideal_image k u _ _ (fun X ↦ Pr[= true | F X].toReal),expectation_const]

theorem local_bound (hk : atRoot k ≤ k) (s r : K) (F : Check) (A : Mask) (f : Body)
    (hf : f ∈ support thin) (v g : Body) :
    let u := total k s r
    let L := A + shift k u
    |expectation tape (fun e ↦ Pr[= true | F (image k u v e g (L,binaryEmbed s ᵥ* L + f))].toReal)
      - expectation tape (fun e ↦ Pr[= true | F (A,response k s r A + e - g)].toReal)| ≤ loss k := by
  dsimp only
  simp_rw [formula k s r A]
  have h := Affine.Lossy.flood (wideRadius k) (retries k) (cost k) (response k s r A)
    (discrepancy k s (total k s r) v f) (narrow k hk s _ v f hf) (fun w ↦ F (A,w-g))
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans h
  rw [PartialSearch.event,PartialSearch.event] at ht
  exact ht

theorem compare (hk : atRoot k ≤ k) (s r : K) (F : Check) :
    |score (real s) (simulator k F (total k s r)) - score (freshPair k s r) F| ≤ loss k := by
  let u := total k s r
  let J (A : Mask) (f : Body) := Pr[= true | simulator k F u (A,binaryEmbed s ᵥ* A + f)].toReal
  have he : score (real s) (simulator k F u) = 𝔼 A, expectation thin (J (A+shift k u)) := by
    simp only [score,Tangent.Twin.fixed,PartialSearch.event,bind_assoc,expectation_pure,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact (Fintype.expect_equiv (Equiv.addRight (shift k u)) _ _ fun _ ↦ rfl).symm
  rw [he]
  simp only [score,freshPair,PartialSearch.event,bind_assoc,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun A ↦ ?_
  let target := expectation tape fun g ↦ expectation tape fun e ↦
    Pr[= true | F (A,response k s r A + e - g)].toReal
  change |expectation thin (J (A+shift k u)) - target| ≤ loss k
  rw [← expectation_const thin target]
  refine iid_average _ _ _ fun f hf ↦ ?_
  simp only [J,simulator,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [← Finset.expect_const (ι := (Body)) Finset.univ_nonempty target]
  exact uniform_average _ _ fun v ↦ iid_average _ _ _ fun g _ ↦ local_bound k hk s r F A f hf v g

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  apply Mask.Transport.Flood.loss_negligible cost (size+2)
  intro i
  simp only [cost,Polynomial.eval_add,Polynomial.eval_ofNat,size_eq]
  have ha : 1 ≤ GSWOneCircular.weight i := by
    unfold GSWOneCircular.weight
    exact Nat.one_le_pow _ _ (by decide)
  have hb := Nat.mul_le_mul_left (dimension i) ha
  nlinarith

end

end FormalProof4FHE.LWE.GSWOneCircular.DifferenceLaw
