import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileBucketGates

/-! # Prediction from high pivot digits and the complete invariant data -/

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

def fitsOffset (i : Idx) (a : Offset k) (v : View k) :=
  Safe k (Orbit.extract (grid k i) g PP (Orbit.levels k) (read v).2) a

theorem offset_exists (i : Idx) (v : View k) : ∃ a, fitsOffset k i a v :=
  safe_exists k _

def bucketStrategy (t : Ticket k) (a : Offset k) : Strategy k :=
  ⟨t.line,fun _ ↦ Swap.fallback k,t.target,fun b ↦ t.reader b ∘ preview k (grid k t.line) a⟩

def bucketHit (t : Ticket k) (a : Offset k) (v : View k) : Prop :=
  fitsOffset k t.line a v ∧ ∃ y, SignedSIS.Solves k v y ∧
    let b := externalBits k (grid k t.line) (leg k y)
    t.target b (hiddenBits k (grid k t.line) (leg k y)) =
      t.reader b (preview k (grid k t.line) a v)

theorem bucket_exposed (t : Ticket k) (a : Offset k) (v : View k)
    (h : bucketHit k t a v) : exposed k (bucketStrategy k t a) v := by
  obtain ⟨ha,y,hy,he⟩ := h
  refine ⟨y,hy,?_⟩
  let s := leg k y
  let b := externalBits k (grid k t.line) s
  change t.target b (hiddenBits k (grid k t.line) s) =
    t.reader b (preview k (grid k t.line) a (corrected k v s (Swap.fallback k) t.line))
  rw [preview_stable k _ _ _ ha]
  exact he

theorem bucket_secure (hl : Hard depth) (B : Polynomial ℕ) (T : ∀ j, Ticket j)
    (A : ∀ j, Offset j) (ht : ∀ j, Allowed j (T j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (bucketHit j (T j) (A j)))) := by
  refine negligible_of_le ?_ (exposed_secure hl (previewPoly B)
    (fun j ↦ bucketStrategy j (T j) (A j))
    (fun j b ↦ ⟨(ht j b).1,preview_reads j _ _ _ (ht j b).2⟩))
  exact fun j ↦ ENNReal.ofReal_le_ofReal (planted_mono j (bucket_exposed j _ _))

abbrev BucketList (m : ℕ) := Offset k → Tickets k m

def bucketAny {m : ℕ} (L : BucketList k m) (v : View k) : Prop :=
  ∃ a l, bucketHit k (L a l) a v

theorem worst_bucket {m : ℕ} (L : BucketList k m) :
    ∃ a l, plantedMass k (bucketAny k L) ≤
      (↑((D^2+1)*(m+1) : ℕ) : ℝ) * plantedMass k (bucketHit k (L a l) a) := by
  let A := fun p : Offset k × Fin (m+1) ↦ bucketHit k (L p.1 p.2) p.1
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ plantedMass k (A i)) Finset.univ_nonempty
  refine ⟨p.1,p.2,?_⟩
  refine le_trans (planted_mono k ?_) ((planted_union_list k A Finset.univ).trans
    ((Finset.sum_le_sum hp).trans ?_))
  · rintro v ⟨a,l,h⟩
    exact ⟨(a,l),Finset.mem_univ _,h⟩
  simp [A,Offset]

theorem bucket_list_secure (hl : Hard depth) (B P : Polynomial ℕ)
    (L : ∀ j, BucketList j (P.eval j)) (ht : ∀ j a l, Allowed j (L j a l) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (bucketAny j (L j)))) := by
  choose a l hm using fun j ↦ worst_bucket j (L j)
  have hh := bucket_secure hl B (fun j ↦ L j (a j) (l j)) a (fun j ↦ ht j _ _)
  refine negligible_of_le ?_ (scaled ((((Polynomial.X+1)^2)^2+1)*(P+1)) hh)
  intro j
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_X]
  exact hm j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
