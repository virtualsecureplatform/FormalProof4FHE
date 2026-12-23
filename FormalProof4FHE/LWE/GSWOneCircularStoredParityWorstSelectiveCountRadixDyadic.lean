import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDiscard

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

instance dyadic_nonzero : NeZero J := ⟨by unfold radius; positivity⟩
attribute [local instance] unit_modulus

def pairTicket (a : Z) (b : Fin W) : Fin (2 * wide + 1) :=
  ⟨W * a.val + b.val,by
    have h := calc
      W * a.val + b.val < W * (a.val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left b.isLt _
      _ ≤ W * J := Nat.mul_le_mul_left _ a.val_lt
      _ = 2 * wide := by unfold wideRadius; ring
    omega⟩

def dyadicTape (x : (U) × V) : Tickets M wide := fun i ↦ pairTicket k (x.1 i) (x.2 i)

theorem pair_down (a : Z) (b : Fin W) :
    downWord k (UniformInterval.value (modulus k) wide (pairTicket k a b)) =
      (↑a.val : S) - Rad := by
  have hu (z : ℕ) : upWord k z = (↑(W*z) : R) := by
    change (↑(W * (z:S).val) : R) = _
    rw [ZMod.val_natCast,← Nat.mul_mod_mul_left _ _ _,radix_factor,ZMod.natCast_mod]
  have he : UniformInterval.value (modulus k) wide (pairTicket k a b) =
      upWord k ((↑a.val : S) - Rad) + b.val := by
    rw [map_sub,hu,hu]
    simp only [UniformInterval.value,pairTicket,wideRadius,Nat.cast_add]
    abel
  rw [he,down_up_low k _ _ b.isLt]

theorem tape_injective : Function.Injective (dyadicTape k) := by
  have h (a : Z) (b : Fin W) : (pairTicket k a b).val / W = a.val := by
    simp only [pairTicket,add_comm (W * a.val),Nat.add_mul_div_left _ _ (chunk_pos k),
      Nat.div_eq_of_lt b.isLt,zero_add]
  intro x y e
  have ha : x.1 = y.1 := by
    funext i
    have he := congrArg (fun t ↦ t.val / W) (congrFun e i)
    simp only [dyadicTape,h] at he
    exact ZMod.val_injective _ he
  refine Prod.ext ha ?_
  funext i
  have he := congrArg Fin.val (congrFun e i)
  simp only [dyadicTape,pairTicket,ha] at he
  exact Fin.ext (Nat.add_left_cancel he)

noncomputable def density := (Fintype.card ((U) × V) : ℝ) / Fintype.card (Tickets M wide)

theorem density_lower : 1 - density k ≤ (M:ℝ) * (1 / (2 * (wide:ℝ)+1)) := by
  have he : J * W = 2 * wide := by unfold wideRadius; ring
  have hc : Fintype.card ((U) × V) = (2 * wide)^M := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← mul_pow,he]
  rw [density,hc]
  simp only [Tickets,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  let a := 2*(wide:ℝ)
  have hn : 0 ≤ a := by unfold a; positivity
  have ht : 1/(a+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := one_add_mul_le_pow (show -2 ≤ -(1/(a+1)) by linarith) M
  rw [show 1 + -(1/(a+1)) = a/(a+1) by field_simp; ring,div_pow] at h
  change 1 - a^M / (a+1)^M ≤ (M:ℝ)*(1/(a+1))
  linarith only [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
