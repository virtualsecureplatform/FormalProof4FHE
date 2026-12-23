import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRound

/-! # Dyadic noise for the reduced key -/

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

local notation "src" => batch D N M w
local notation "arith" => (scaleCost w + adder w)

theorem lift_low_bit (b : b₀) (j : Fin M) (a : Fin w) :
    (word w (liftBody k (lowBody k b) j)).getLsbD a.val =
      if a.val < scale k + 1 then (word w (b j)).getLsbD a.val else false := by
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,Bool.true_and]
  rw [liftBody,lowBody,ZMod.val_natCast,ZMod.val_natCast,show ∀ x : ℕ, x % D = x % 2^w from fun _ ↦ rfl,
    Nat.testBit_mod_two_pow,decide_eq_true a.isLt,Bool.true_and,
    show J = 2^(scale k+1) by rw [pow_succ']; rfl,Nat.testBit_mod_two_pow]
  split <;> simp [*]

theorem low_gates (j : Fin M) :
    Has (src) w (fun X ↦ liftBody k (lowBody k X.2) j) 0 := by
  have h (a : Fin w) : Builds (src)
      {fun X ↦ (word w (liftBody k (lowBody k X.2) j)).getLsbD a.val} 0 := by
    simp only [lift_low_bit]
    split
    · exact single ⟨(none,j,a),rfl⟩
    exact .constant _ _
  simpa only [mul_zero] using! bank _ h

theorem undither_gates : BatchSize (src) w (undither k i) arith := by
  have hq : D = 2^w := rfl
  have ht : BatchSize (src) w (fun X ↦ X) 0 := input
  constructor
  · intro l j
    by_cases he : l = i
    · simp only [undither,Matrix.sub_apply,Sketch.patch,Matrix.of_apply,ite_eq_left he]
      simp only [sub_eq_add_neg]
      exact (plus hq (ht.mask l j) (negate hq (low_gates k j))).budget (by omega)
    simp only [undither,Matrix.sub_apply,Sketch.patch,Matrix.of_apply,ite_eq_right he,Pi.zero_apply,sub_zero]
    exact (ht.mask l j).budget (Nat.zero_le _)
  intro j
  simp only [undither,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply]
  exact (plus hq (ht.body j) (negate hq (low_gates k j))).budget (by omega)

theorem dither_gates : BatchSize (src) w (dither k i z) arith := by
  have hq : D = 2^w := rfl
  have ht : BatchSize (src) w (fun X ↦ X) 0 := input
  constructor
  · intro l j
    exact (plus hq (ht.mask l j) (constant (Sketch.patch i (liftBody k z) l j))).budget (by omega)
  intro j
  exact (plus hq (ht.body j) (constant (liftBody k z j))).budget (by omega)

noncomputable def roundPoly : Polynomial ℕ :=
  let d := (Polynomial.X+1)^2
  let a := d*(4*d+2)
  (Tangent.Clique.Direct.Flip.Original.size+1)*rowPolynomial*d*(d*(2*a)+a)

theorem round_poly : (N+1)*M*w*arith ≤ roundPoly.eval k := by
  have he : roundPoly.eval k = (N+1)*M*(width k)*(scaleCost (width k) + adder (width k)) := by
    simp only [roundPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
      Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
    rfl
  rw [he]
  have hw : w ≤ width k := Nat.sub_le _ _
  unfold Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.scaleCost adder
  gcongr

theorem prep_fits (P : Polynomial ℕ) (hg : SmallFits k g (P.eval k))
    (T : (SmallBatch) → SmallBatch) (ht : BatchSize (src) w T arith) :
    SmallFits k (g ∘ T) ((roundPoly + P).eval k) := by
  intro j
  have h := (hg j).subst T
  unfold pull at h
  rw [Set.image_singleton] at h
  rw [Polynomial.eval_add]
  exact ((bundle ht).series h).budget (Nat.add_le_add (round_poly k) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
