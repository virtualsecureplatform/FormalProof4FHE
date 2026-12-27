import FormalProof4FHE.LWE.GSWOneCircularQuadraticSpacePolar

/-! # Matching both evaluations with their original fresh error law -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticSpace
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
open GSWBinaryRandomization (Monomial monomialValue)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "b" => GSWOneCircular.weight k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "thin" => ProbComp.sampleIID (count k) (NativeDouble.noise k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

noncomputable def fee := Reduction.loss M (wideRadius k) (retries k) (3*b)

theorem negligible_fee : negligible (fun i ↦ ENNReal.ofReal (fee i)) := by
  apply Mask.Transport.Flood.loss_negligible (fun i ↦ 3*GSWOneCircular.weight i) 2
  intro i
  rw [Polynomial.eval_ofNat]
  omega

def evaluate (d : offer) (A : Mask) (x : Body) :=
  tape >>= fun e ↦ d (save (A,x+e))

noncomputable def scoreAt (d : offer) (A : Mask) (x : Body) :=
  Pr[= true | evaluate k d A x].toReal

theorem range (d : offer) (A : Mask) (x : Body) :
    0 ≤ scoreAt k d A x ∧ scoreAt k d A x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  simpa only [scoreAt,ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (show Pr[= true | evaluate k d A x] ≤ 1 from
      probOutput_le_one)

theorem moved (d : offer) (A : Mask) (x y : Body)
    (h : ∀ j, (mag ((x-y) j)).natAbs ≤ 3*b) :
    |scoreAt k d A x - scoreAt k d A y| ≤ fee k := by
  have hh := Affine.Lossy.flood (wideRadius k) (retries k) (3*b) y (x-y) h
    (fun z ↦ d (save (A,z)))
  rw [add_sub_cancel] at hh
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

noncomputable def freshAt (d : offer) (A : Mask) (s : K) (w : Slot) :=
  scoreAt k d A (binaryEmbed s ᵥ* A + Q s + embed k w)

noncomputable def average (d : offer) (A : Mask) (w : Slot) :=
  𝔼 s, freshAt k d A s w

theorem ordinary (d : offer) (A : Mask) (w : Slot) :
    average k d A w = ResponseEnergy.average k d A (embed k w) := by
  simp only [average,freshAt,scoreAt,evaluate,PartialSearch.event,ResponseEnergy.average,
    ResponseEnergy.point,ResponseEnergy.rate,ResponseEnergy.signal]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (expectation _)
  funext e
  rw [add_right_comm _ (embed k w)]

theorem zero (d : offer) (A : Mask) :
    average k d A 0 = ResponseEnergy.average k d A 0 := by rw [ordinary,map_zero]

theorem small_noise (hk : atRoot k ≤ k) (f : Body) (hf : f ∈ support thin) (j : Fin M) :
    (mag (f j)).natAbs ≤ b :=
  (NativeDouble.supported k f hf j).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < NativePad.base k by unfold NativePad.base; positivity)).trans
      (NativeDouble.enough k hk))

theorem plus_match (hk : atRoot k ≤ k) (d : offer) (A : Mask) (s r : K)
    (w : Slot) (f : Body) (hf : f ∈ support thin) :
    let L := A + shift k (total k s r)
    |scoreAt k d A (binaryEmbed s ᵥ* L + f + embed k w) -
      freshAt k d A s (w + cross k s r)| ≤ fee k := by
  dsimp only
  apply moved
  have he : binaryEmbed s ᵥ* (A + shift k (total k s r)) + f + embed k w -
      (binaryEmbed s ᵥ* A + Q s + embed k (w + cross k s r)) = f - error k s := by
    rw [vecMul_add,map_add]
    rw [eq_sub_of_add_eq (shared k s r).symm]
    abel
  rw [he]
  intro j
  rw [Pi.sub_apply]
  exact (centeredRepr_sub_natAbs_le _ _).trans
    ((Nat.add_le_add (small_noise k hk f hf j) (error_bound k s j)).trans (by omega))

theorem minus_match (hk : atRoot k ≤ k) (d : offer) (A : Mask) (s r : K)
    (w : Slot) (f : Body) (hf : f ∈ support thin) :
    let L := A + shift k (total k s r)
    |scoreAt k d A (total k s r ᵥ* L - (binaryEmbed s ᵥ* L + f) + embed k w) -
      freshAt k d A r (w + cross k s r)| ≤ fee k := by
  dsimp only
  apply moved
  have he : total k s r ᵥ* (A + shift k (total k s r)) -
      (binaryEmbed s ᵥ* (A + shift k (total k s r)) + f) + embed k w -
      (binaryEmbed r ᵥ* A + Q r + embed k (w + cross k s r)) = 0 - (f + error k r) := by
    rw [vecMul_add,vecMul_add,map_add,eq_sub_of_add_eq (swapped k s r).symm]
    simp only [total,add_vecMul]
    abel
  rw [he]
  intro j
  rw [Pi.sub_apply,Pi.zero_apply,Pi.add_apply]
  have hz := centeredRepr_natCast_natAbs_le (q := modulus k) 0
  rw [Nat.cast_zero] at hz
  exact (centeredRepr_sub_natAbs_le _ _).trans (le_trans
    (Nat.add_le_add hz ((centeredRepr_add_natAbs_le _ _).trans
      (Nat.add_le_add (small_noise k hk f hf j) (error_bound k r j)))) (by omega))

theorem single_match (hk : atRoot k ≤ k) (d : offer) (A : Mask) (s : K) (w : Slot)
    (f : Body) (hf : f ∈ support thin) :
    |scoreAt k d A (binaryEmbed s ᵥ* (A + shift k 0) + f + embed k (w+w)) -
      freshAt k d A s ((w-square k s)+(w-square k s))| ≤ fee k := by
  apply moved
  rw [linear_part,vecMul_add,map_add,map_add,map_add,map_sub]
  have hh : ∀ x y z t : (Body), x + y + f + (z+z) -
      (x + (y+(t+t)+error k s) + ((z-t)+(z-t))) = f - error k s := by
    intros
    abel
  rw [hh]
  intro j
  rw [Pi.sub_apply]
  exact (centeredRepr_sub_natAbs_le _ _).trans
    ((Nat.add_le_add (small_noise k hk f hf j) (error_bound k s j)).trans (by omega))

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticSpace
