import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSplice

/-! # Binary witnesses on a block of public masks -/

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


theorem direct_wire (a : Coords k) (j : Fin d₀) :
    Has (lowInputs k) w (fun C ↦ C a j) 0 := by
  apply Builds.wires
  rintro _ ⟨b,rfl⟩
  exact ⟨((a,j),b),rfl⟩

local notation "arith" => (scaleCost w + adder w)

theorem supply_gates :
    BatchSize (lowInputs k) w (supply k z A v) arith := by
  constructor
  · intro a j
    simp only [supply,replaceBlock,Matrix.of_apply,splicePublic]
    by_cases h : j.val < d₀
    · simp only [dite_eq_left h]
      exact (direct_wire k _ _).budget (Nat.zero_le _)
    simp only [dite_eq_right h]
    exact (constant (A a j)).budget (Nat.zero_le _)
  intro j
  have he : Has (lowInputs k) w (fun C ↦ splicePublic k v (C (.inl ())) j) 0 := by
    by_cases h : j.val < d₀
    · simp only [splicePublic,dite_eq_left h]
      exact direct_wire k _ _
    simp only [splicePublic,dite_eq_right h]
    exact constant _
  exact (plus (show D = 2^w from rfl) he (constant (dyadicError k z j))).budget (by omega)

def directSolver (C : LowColumns k) := directVector k (g (supply k z A v C))

noncomputable def directCost (P : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.X+1)^2 * (roundPoly + P + 1)

theorem direct_gates (P : Polynomial ℕ) (hg : SmallFits k g (P.eval k)) :
    LowFits k (directSolver k g z A v) ((directCost P).eval k) := by
  rintro (_|a|c)
  · exact (constant (-1:S)).budget (Nat.zero_le _)
  · have ht := (hg a).subst (supply k z A v)
    unfold pull at ht
    rw [Set.image_singleton] at ht
    have hb := (bundle (supply_gates k z A v)).series ht
    change Has _ _ (fun C ↦ if g (supply k z A v C) a then (1:S) else 0) _
    apply (IntervalCover.Circuit.Gates.Validation.select («w» := w) hb (constant (1:S))).budget
    simp only [directCost,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,add_zero]
    exact Nat.mul_le_mul (Nat.sub_le (width k) L)
      (Nat.add_le_add (Nat.add_le_add (round_poly k) le_rfl) le_rfl)
  exact (constant (0:S)).budget (Nat.zero_le _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
