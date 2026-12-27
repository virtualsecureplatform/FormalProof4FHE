import FormalProof4FHE.LWE.GSWOneCircularOppositePlantProjection

/-! # Zero responses under a planted second secret -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ZeroResponse
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open ProjectionFibers (opposite halves)
open HelperEntropy (force)
open SimultaneousKeys (seeds generate joint actual shift)
open OppositePlant (plant planted)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)

/-! ## Conditioned masks with an independent fresh zero response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "idx" => atRoot k
local notation "m" => count (atRoot k) + count (atRoot k)
local notation "Pmat" => HelperEntropy.Projection k

local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Toss" => Recycle.Coins (count (atRoot k) + count (atRoot k)) (count k)
local notation "Err" => Matrix (Fin N) (Fin (m)) (ZMod (modulus (atRoot k)))
local notation "fee" => HelperEntropy.charge k
local notation "Seed" => (Low) × (Toss) × Base k × (Err)
local notation "aux" => NativeAux.compressedView k
local notation "Dtest" => ViewObserver k

def projected (hk : idx ≤ k) (s : Ks) (z : Obs) (C : Pmat) : ProbComp O := do
  let x ← seeds k
  let e ← Noise
  return save (generate k hk C x e s + z)

def mask (C : Pmat) (x : Seed) : Mask :=
  expand (modulus k) x.1 x.2.1 (C * x.2.2.1 + x.2.2.2)

def zeros (t : Ks) (B : Mask) (C : Pmat) : ProbComp O := do
  let x ← seeds k
  let e ← Noise
  let A := mask k C x + B
  return save (A,binaryEmbed t ᵥ* A + e)

theorem average (hk : idx ≤ k) (s : Ks) (z : Obs) (D : Dtest) :
    score (aux hk s z) D = 𝔼 C, score (projected k hk s z C) D := by
  rw [score,PartialSearch.event,SimultaneousKeys.expand_mean]
  simp only [score,projected,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event]

theorem unit (P : ProbComp O) (D : Dtest) : |score P D| ≤ 1 := by
  rw [score,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem difference (hk : idx ≤ k) (s t : Ks) (z : Obs) (C : Pmat)
    (hC : binaryEmbed t ᵥ* C = binaryEmbed s ᵥ* C) (hz : z.2 = binaryEmbed t ᵥ* z.1)
    (x : Seed) (e : Y) :
    generate k hk C x e s + z =
      (mask k C x + z.1, compressed (modulus_split k hk) x.2.1 x.2.2.1
        (binaryEmbed t ᵥ* C) + binaryEmbed t ᵥ* z.1 + e) := by
  refine Prod.ext rfl ?_
  simp only [SimultaneousKeys.generate,SimultaneousKeys.raw,Prod.snd_add,hz,hC]
  abel

theorem eq_body (hk : idx ≤ k) (t : Ks) (z : Mask) (C : Pmat) (x : Seed) :
    binaryEmbed t ᵥ* (mask k C x + z) =
      compressed (modulus_split k hk) x.2.1 x.2.2.1 (binaryEmbed t ᵥ* C) +
      binaryEmbed t ᵥ* z + perturb (modulus_split k hk) x.1 x.2.1 x.2.2.2 t := by
  rw [vecMul_add,mask,HelperEntropy.factor (modulus_split k hk)]
  abel

theorem refresh (hk : idx ≤ k) (s t : Ks) (z : Obs) (C : Pmat)
    (hC : binaryEmbed t ᵥ* C = binaryEmbed s ᵥ* C) (hz : z.2 = binaryEmbed t ᵥ* z.1)
    (D : Dtest) :
    |score (projected k hk s z C) D - score (zeros k t z.1 C) D| ≤ fee := by
  rw [abs_sub_comm]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  simp only [zeros,projected,bind_assoc,LawfulMonad.pure_bind]
  apply tvDist_bind_left_le_const
  intro x hx
  simp only [difference k hk s t z C hC hz,eq_body k hk]
  exact flood (wideRadius k) (retries k) _ _ _
    (SimultaneousKeys.small k hk _ _ _ (SimultaneousKeys.bound_seeds k x hx) t)
    (fun b ↦ D (save (mask k C x + z.1,b)))

end

/-! ## From a shifted projection to an ordinary fresh zero opening -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "idx" => atRoot k

local notation "aux" => NativeAux.compressedView k
local notation "opp" => ProjectionFibers.opposite
local notation "Dtest" => ViewObserver k
local notation "testLaw" => NativeHints.translated k
local notation "Bound" => OppositePlant.Room k
local notation "realGame" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroGame" => GSWOneCircular.zero (native k) N pub (fresh k)

def adjustment (s : Ks) (p : Fin N) : Mask := (shift k s p).1

noncomputable def paid (i : ℕ) := (1/2:ℝ)^i + HelperEntropy.charge i

theorem paid_small : negligible (fun i ↦ ENNReal.ofReal (paid i)) :=
  negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible HelperEntropy.charge_small

noncomputable def conditional (s t : Ks) (B : Mask) (D : Dtest) :=
  𝔼 C, score (zeros k t B (plant k s t C)) D

theorem move (hk : idx ≤ k) (hr : Bound) (s : Ks) (p : Fin N) (D : Dtest) :
    |score (joint k hk s p) D -
      𝔼 t ∈ opp s p, conditional k s t (adjustment k s p) D| ≤ paid k := by
  rw [SimultaneousKeys.joint,average]
  let f := fun C ↦ score (projected k hk s (shift k s p) C) D
  refine (abs_sub_le _ (𝔼 t ∈ opp s p, 𝔼 C, f (plant k s t C)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact OppositePlant.hide k hr s p f fun _ ↦ unit k _ D
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans
    (Finset.expect_le (OppositePlant.nonempty s p) fun t ht ↦ ?_)
  rw [conditional,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun C _ ↦
    refresh k hk s t _ _ (planted k s t C)
      (SimultaneousKeys.target k s t p (Finset.mem_filter.mp ht).2) D)

theorem stay (hk : idx ≤ k) (hr : Bound) (t : Ks) (p : Fin N) (D : Dtest) :
    |score (aux hk t 0) D - 𝔼 s ∈ opp t p, conditional k s t 0 D| ≤ paid k := by
  rw [average]
  let f := fun C ↦ score (projected k hk t 0 C) D
  refine (abs_sub_le _ (𝔼 s ∈ opp t p, 𝔼 C, f (plant k s t C)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact OppositePlant.hide_flip k hr t p f fun _ ↦ unit k _ D
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans
    (Finset.expect_le (OppositePlant.nonempty t p) fun s _ ↦ ?_)
  rw [conditional,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun C _ ↦
    refresh k hk t t 0 _ rfl (by simp) D)

theorem source_eq (D : Dtest) :
    score realGame D = 𝔼 s, score (actual k s) D := by
  rw [score,probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (real_normalized _ _ _ _) D)]
  simp only [score,SimultaneousKeys.actual,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem zero_eq (D : Dtest) : score zeroGame D = 𝔼 t, score (testLaw t 0) D := by
  rw [Tangent.Clique.Direct.Complement.zero_score]
  simp only [score,NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,add_zero]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ZeroResponse
