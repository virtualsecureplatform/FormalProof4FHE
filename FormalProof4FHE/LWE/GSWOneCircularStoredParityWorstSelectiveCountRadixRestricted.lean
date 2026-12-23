import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDirectRate

/-! # Extraction on arbitrary large sets of secrets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))


local notation "blocks" => ($ᵗ (B₀))
variable (A : Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (radixSize k)))
  (B : Matrix (Fin (dimension k)) (Fin (depth k)) (ZMod (radixSize k)))


variable (v : Fin (count k) → ZMod (radixSize k))


variable (m : ℕ) (u : (Fin m → Bool) → Secret k)

def restrictedDraw : ProbComp (LowColumns k) := do
  let H ← $ᵗ LowSeed k
  let Y ← blocks
  let t ← $ᵗ (Fin m → Bool)
  return directMatrix k (u t) Y H

theorem restricted_distance (hu : Function.Injective u) (K : LowColumns k → ProbComp Bool) :
    (restrictedDraw k m u >>= K).boolDistAdvantage (($ᵗ LowColumns k) >>= K) ≤
      Real.sqrt ((D:ℝ)^d₀ / 2^m) / 2 := by
  let F := fun _ : Secret k ↦ (0 : V₀)
  let l := AddMonoidHom.id (V₀)
  let h := fun Y t ↦ Sketch.hash l F Y (u t)
  have hh : IsTwoUniversal (B₀) (Fin m → Bool) (V₀) h := by
    intro a b hab
    exact Sketch.universal l F (fun x ↦ ⟨x,rfl⟩) _ _ (hu.ne hab)
  have hr : evalDist (restrictedDraw k m u >>= K) =
      evalDist (hashed h >>= directPost k K) := by
    simp only [restrictedDraw,hashed,bind_assoc,pure_bind,directPost,h,Sketch.hash,F,l,
      AddMonoidHom.id_apply,add_zero,directMatrix]
    rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _
  have hi : evalDist (LeftoverHash.ideal >>= directPost k K) =
      evalDist (($ᵗ LowColumns k) >>= K) := by
    rw [evalDist_bind,SeededProductTV.evalDist_ideal_eq_joint,← evalDist_bind,
      ← random_low k K]
    simp only [SeededProductTV.joint,bind_assoc,pure_bind,directPost]
    conv_rhs => rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl hr,← probOutput_congr (rfl : true = true) hi]
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le _ _ _).trans ?_)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    Nat.cast_ofNat] using leftover_hash_lemma h hh

def reserve := w * d₀ + 2*k

theorem reserve_bound (hm : reserve k ≤ m) :
    Real.sqrt ((D:ℝ)^d₀ / 2^m) / 2 ≤ (1/2:ℝ)^k := by
  refine (div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans ?_
  rw [show D = 2^w from rfl,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold reserve at hm; rw [Nat.mul_comm k 2]; exact hm)

noncomputable def blockRate :=
  expectation blocks fun Y ↦ recovers k s g (supply k z A v (directMatrix k s Y 0))

noncomputable def freeRate :=
  Pr[= true | ($ᵗ LowColumns k) >>= lowCheck k (directSolver k g z A v)].toReal

theorem restricted_bound (hu : Function.Injective u) (hm : reserve k ≤ m) :
    (expectation ($ᵗ (Fin m → Bool)) fun t ↦ blockRate k (u t) g z A v) ≤
      freeRate k g z A v + (1/2:ℝ)^k := by
  let K := lowCheck k (directSolver k g z A v)
  refine le_trans (b := Pr[= true | restrictedDraw k m u >>= K].toReal) ?_
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans
      ((restricted_distance k m u hu K).trans (reserve_bound k m hm))))
  rw [PartialSearch.event]
  simp only [K,restrictedDraw,Span.bind_E,expectation_pure,lowCheck,← RandomCheck.indicator,
    decide_eq_true_eq]
  rw [← expectation_const ($ᵗ LowSeed k) (expectation ($ᵗ (Fin m → Bool)) _)]
  apply Span.mono_E
  intro H
  unfold blockRate
  rw [swap ($ᵗ (Fin m → Bool))]
  apply Span.mono_E
  intro Y
  apply Span.mono_E
  intro t
  unfold recovers
  split
  · next h =>
      have he : directSolver k g z A v (directMatrix k (u t) Y H) = directVector k (u t) :=
        congrArg (directVector k) h
      rw [he,ite_eq_left (direct_solves k _ Y H)]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
