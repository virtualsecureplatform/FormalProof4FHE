import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixExceptional

/-! # Bounding recovery with secret-dependent replacements -/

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


abbrev Setting (j : ℕ) :=
  (Fin (count j) → ZMod (2 * radius j)) ×
    Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (radixSize j)) ×
    (Fin (count j) → ZMod (radixSize j))

theorem free_max : ∃ x : Setting k, ∀ y : Setting k,
    freeRate k g y.1 y.2.1 y.2.2 ≤ freeRate k g x.1 x.2.1 x.2.2 := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun y : Setting k ↦ freeRate k g y.1 y.2.1 y.2.2) Finset.univ_nonempty
  exact ⟨x,fun y ↦ hx y (Finset.mem_univ y)⟩

noncomputable def bestSetting := (free_max k g).choose
noncomputable def freeMax :=
  let x := bestSetting k g
  freeRate k g x.1 x.2.1 x.2.2

theorem free_le : freeRate k g z A v ≤ freeMax k g :=
  (free_max k g).choose_spec (z,A,v)

theorem free_negligible (hs : UniformSIS) (P : Polynomial ℕ) (G : ∀ j, RadixGuess j)
    (hg : ∀ j, SmallFits j (G j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (freeMax j (G j))) := by
  let x := fun j ↦ bestSetting j (G j)
  exact low_sis_secure hs (directCost P)
    (fun j ↦ directSolver j (G j) (x j).1 (x j).2.1 (x j).2.2)
    (fun j ↦ direct_gates j _ _ _ _ P (hg j))

def encodable (labels : Secret k → (b₀)) : Prop :=
  withinCapacity k (Finset.univ.image labels)

attribute [local irreducible] freeRate

theorem code_bound (labels : Secret k → (b₀)) (hc : encodable k labels) :
    suppliedRate k g z A labels ≤
      freeMax k g + (1/2:ℝ)^k + (1/2:ℝ)^k + (1/2:ℝ)^k := by
  let T := Finset.univ.image labels
  refine le_trans ?_ (add_le_add le_rfl (exceptions_rare k g z A T hc))
  rw [← expectation_const secrets (freeMax k g + _ + _),← expectation_add]
  apply Span.mono_E
  intro t
  have hl := free_le k g z A (labels t)
  by_cases h : t ∈ exceptions k g z A T
  · rw [ite_eq_left h]
    have hn : 0 ≤ freeMax k g := by
      unfold freeMax freeRate
      exact ENNReal.toReal_nonneg
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (event_range blocks (fun Y ↦
      g (supply k z A (labels t) (directMatrix k t Y 0)) = t)).2
  rw [ite_eq_right h,add_zero]
  have he : t ∉ exceptional k g z A (labels t) :=
    fun ht ↦ h (Finset.mem_biUnion.mpr ⟨labels t,Finset.mem_image_of_mem labels
      (Finset.mem_univ _),ht⟩)
  have hn : blockRate k t g z A (labels t) <
      freeRate k g z A (labels t) + (1/2:ℝ)^k + (1/2:ℝ)^k :=
    lt_of_not_ge fun hn ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  exact hn.le.trans (add_le_add (add_le_add hl le_rfl) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
