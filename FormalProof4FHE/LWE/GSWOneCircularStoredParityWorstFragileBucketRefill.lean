import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucketSecurity

/-! # Refilling only the low digits while preserving the signed SIS matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

abbrev DigitsAt := Triangle.Index (depth k) → Fin (radix k)

def liftDigits (z : DigitsAt k) : Z := fun u ↦ ((z u).val : R)

def refill (z : DigitsAt k) (v : View k) : View k :=
  save (read v + (0,spread (liftDigits k z)))

def digitsAt (a : Offset k) (v : View k) : DigitsAt k :=
  fun u ↦ ⟨(extract (read v).2 u + (a.val:R)).val % radix k,
    Nat.mod_lt _ (by unfold radix; positivity)⟩

theorem refill_actual (a : Offset k) (v : View k) :
    read (refill k E (digitsAt k E a v) (preview k E a v)) = read v := by
  refine Prod.ext ?_ ?_
  · simp [refill,preview,trimmed,unpack,readView_storeTranscript]
  simp only [refill,unpack,readView_storeTranscript,Prod.snd_add]
  exact recover k E a v

theorem refill_matrix (a : Offset k) (z : DigitsAt k) (v : View k) :
    SignedSIS.matrix k (refill k E z (preview k E a v)) = SignedSIS.matrix k v := by
  have hz (x : Z) (j : Fin (TopBit.length k)) : spread x (TopBit.row k j) = 0 := by
    rw [TopBit.row,Orbit.spread,Fin.addCases_left]
  refine congrArg (SignedSIS.augment k) (table_match k _ _ ?_ ?_)
  · simp [refill,preview,trimmed,unpack,readView_storeTranscript]
  intro j
  simp only [refill,preview,trimmed,unpack,readView_storeTranscript,Prod.snd_add,
    Pi.add_apply,Pi.sub_apply,hz,sub_zero,add_zero]

theorem refill_reads (z : DigitsAt k) (u : Reader k) {P : Polynomial ℕ}
    (hu : Reads k u (P.eval k)) : Reads k (u ∘ refill k E z) ((queryPoly P).eval k) := by
  intro i
  rw [IntervalCover.Circuit.Gates.Decode.query_eval]
  exact (Correction.translate g PP (show modulus k = 2^W by unfold modulus; rfl)
    _ (hu i) (0,spread (liftDigits k z))).budget (Nat.le_succ _)

variable (i : Fin (prime k ^ 2)) (G : SignedSIS.Solver k)

def refillTicket (z : DigitsAt k) : Ticket k :=
  ⟨i,fun _ ↦ initialTags k i,fun _ ↦
    outputTag k (signedPrefix k G) (initialTags k) i ∘ refill k (grid k i) z⟩

theorem refill_allowed {B : Polynomial ℕ} (hf : Fits k (signedPrefix k G) (B.eval k))
    (z : DigitsAt k) : Allowed k (refillTicket k i G z) ((queryPoly B).eval k) := by
  intro b
  refine ⟨select_balanced (initial k),refill_reads k (grid k i) z
    (outputTag k (signedPrefix k G) (initialTags k) i) (P := B) ?_⟩
  intro l
  exact hf (grid k i (.inl (initial k l)))

def refillHit (a : Offset k) (z : DigitsAt k) (v : View k) : Prop :=
  fitsOffset k i a v ∧
    let w := refill k (grid k i) z (preview k (grid k i) a v)
    SignedSIS.Solves k w (G w)

theorem refill_bucket (a : Offset k) (z : DigitsAt k) (v : View k)
    (h : refillHit k i G a z v) : bucketHit k (refillTicket k i G z) a v := by
  let w := refill k (grid k i) z (preview k (grid k i) a v)
  have hw : SignedSIS.Solves k w (G w) := h.2
  refine ⟨h.1,G w,⟨hw.1,hw.2.1,?_⟩,rfl⟩
  rw [← refill_matrix k (grid k i) a z v]
  exact hw.2.2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
