import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRestricted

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


noncomputable def exceptional : Finset (Secret k) :=
  Finset.univ.filter fun t ↦ freeRate k g z A v + (1/2:ℝ)^k + (1/2:ℝ)^k ≤
    blockRate k t g z A v

theorem exceptional_size :
    (exceptional k g z A v).card < 2^(reserve k) := by
  by_contra! h
  have hc : Fintype.card (Fin (reserve k) → Bool) ≤
      Fintype.card (↥(exceptional k g z A v)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let u := fun t ↦ (f t).val
  have hu : Function.Injective u := fun _ _ he ↦ f.injective (Subtype.ext he)
  have hb := restricted_bound k g z A v (reserve k) u hu le_rfl
  have he : freeRate k g z A v + (1/2:ℝ)^k + (1/2:ℝ)^k ≤
      freeRate k g z A v + (1/2:ℝ)^k := by
    refine le_trans ?_ hb
    conv_lhs => rw [← expectation_const ($ᵗ (Fin (reserve k) → Bool)) (_ + _)]
    apply Span.mono_E
    intro t
    exact (Finset.mem_filter.mp (f t).property).2
  exact (not_le_of_gt (lt_add_of_pos_right _ (by positivity))) he


variable (T : Finset (Fin (count k) → ZMod (radixSize k)))

def withinCapacity : Prop := T.card * 2^(reserve k + k) ≤ 2^N

noncomputable def exceptions := T.biUnion (exceptional k g z A)

theorem exceptions_rare (ht : withinCapacity k T) :
    (expectation secrets fun t ↦ if t ∈ exceptions k g z A T then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k := by
  have h : (exceptions k g z A T).card ≤ T.card * 2^(reserve k) := by
    refine Finset.card_biUnion_le.trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using
      (Finset.sum_le_sum (s := T) fun b _ ↦ (exceptional_size k g z A b).le)
  have hc : (exceptions k g z A T).card * 2^k ≤ 2^N := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [Nat.mul_assoc,← pow_add]
    exact ht
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    mul_one,Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show N = binaryDimension k by exact Nat.mul_one _] at hc
  exact_mod_cast hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
