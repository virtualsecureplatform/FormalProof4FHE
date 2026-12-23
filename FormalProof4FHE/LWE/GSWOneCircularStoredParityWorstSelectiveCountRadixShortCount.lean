import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixEncoder

/-! # Information budget of the short public block -/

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



theorem range_success (p : Secret k → Secret k) (a : ℕ)
    (h : (Finset.univ.image p).card * 2^a ≤ 2^N) :
    (expectation secrets fun t ↦ if p t = t then (1:ℝ) else 0) ≤ (1/2:ℝ)^a := by
  have he : (Finset.univ.filter (fun t ↦ p t = t)).card * 2^a ≤ 2^N := by
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) h
    intro t ht
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
  classical
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Secret,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  conv at he => rhs; rw [show N = binaryDimension k by exact Nat.mul_one _]
  exact_mod_cast he

theorem union_range {Y : Type} [Fintype Y]
    (p : Secret k → Secret k) (f : Secret k → Y → Secret k)
    (h : ∀ t, ∃ u, p t = f t u) (l : ℕ)
    (hl : ∀ u, (Finset.univ.image (fun t ↦ f t u)).card ≤ l) :
    (Finset.univ.image p).card ≤ Fintype.card Y * l := by
  let T := fun u ↦ Finset.univ.image (fun t ↦ f t u)
  have he : Finset.univ.image p ⊆ Finset.univ.biUnion T := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u,hu⟩ := h t
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨t,Finset.mem_univ _,hu.symm⟩⟩
  refine (Finset.card_le_card he).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ hl u)

set_option maxHeartbeats 650000 in
theorem short_count (labels : Secret k → (b₀)) (hc : encodable k labels) :
    suppliedRate k g z A labels ≤ (1/2:ℝ)^(3*k) := by
  unfold suppliedRate
  rw [swap secrets,← expectation_const blocks ((1/2:ℝ)^(3*k))]
  apply Span.mono_E
  intro Y
  let f := fun u b ↦ g (supply k z A u (packLow k 0 Y b))
  refine le_trans ?_ (range_success k (fun t ↦ f (labels t) (binaryEmbed t ᵥ* Y)) (3*k) ?_)
  · apply Span.mono_E
    intro t
    change (@ite ℝ (f (labels t) (binaryEmbed t ᵥ* Y) = t) (Classical.propDecidable _) 1 0) ≤ _
    split_ifs <;> exact le_rfl
  have h := union_range k (fun t ↦ f (labels t) (binaryEmbed t ᵥ* Y))
    (fun t b ↦ f (labels t) b) (fun _ ↦ ⟨_,rfl⟩) (Finset.univ.image labels).card
    (fun b ↦ by
      change (Finset.univ.image ((fun u ↦ f u b) ∘ labels)).card ≤ _
      rw [Finset.image_comp]
      exact Finset.card_image_le)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,show D^d₀ = 2^(w*d₀) from (pow_mul _ _ _).symm,
    Nat.mul_comm (2^(_ * _)),Nat.mul_assoc,← pow_add,show w*d₀+3*k = reserve k + k by
      unfold reserve; omega]
  exact hc

theorem short_unconditional (F : Encoder k) (hf : narrow k F) :
    codedWins k g F ≤ (1/2:ℝ)^(3*k) := by
  unfold codedWins
  conv_rhs => rw [← expectation_const masks ((1/2:ℝ)^(3*k))]
  apply Span.mono_E
  intro X
  rw [← expectation_const ($ᵗ U) ((1/2:ℝ)^(3*k))]
  exact Span.mono_E _ fun b ↦ short_count k g b X _ (hf X b)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
