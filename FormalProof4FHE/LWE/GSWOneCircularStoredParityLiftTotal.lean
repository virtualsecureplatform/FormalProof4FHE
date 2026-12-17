import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBalancedSIS
import FormalProof4FHE.LWE.GSWOneCircularOrbitMaximal

/-! # Total pair weight on a Hamming slice without dividing residues by two -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)

def total : Piv →+ R where
  toFun z := ∑ u, z u
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem edge_comm (i j : I) : edge k i j = edge k j i := by
  have h : pairBits k i j = pairBits k j i := by funext a; simp [pairBits,or_comm]
  rw [edge,h,edge]

theorem edge_unit (i j : I) (h : i < j) (u : J) :
    edge k i j u = if u = Triangle.rank i j h then -1 else 0 := by
  have he : pairBits k i j = Orbit.two (Triangle.rank i j h) := by
    funext a; simp [pairBits,Orbit.two,Half.pair_rank]
  rw [edge,he,Orbit.unit_signal]

theorem total_edge (i j : I) (h : i ≠ j) : total k (edge k i j) = -1 := by
  change (∑ u, edge k i j u) = -1
  rcases lt_or_gt_of_ne h with h|h
  · simp [edge_unit k i j h]
  simp_rw [edge_comm k i j,edge_unit k j i h]
  simp

def bitsOf (S : Finset I) : Secret k := fun i ↦ decide (i ∈ S)

theorem insert_eq (S : Finset I) (i : I) (hi : i ∉ S) :
    sig (bitsOf k (insert i S)) = sig (bitsOf k S) + ∑ j ∈ S, edge k i j := by
  funext u
  obtain ⟨a,b,hab,rfl⟩ := Triangle.covers u
  have he (j : I) (_hj : j ∈ S) :
      edge k i j (Triangle.rank a b hab) =
        (if i = a then (if j = b then (-1:R) else 0) else 0) +
        (if i = b then (if j = a then (-1:R) else 0) else 0) := by
    have ha := hab.ne
    by_cases h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [edge_unit k _ _ hab,ha]
      rw [edge_comm]
      simp [edge_unit k _ _ hab,Ne.symm ha]
    have hz := supported k i j a b h
    simp only [entry_eq,dite_eq_left ha,Triangle.slot,min_eq_left hab.le,max_eq_right hab.le] at hz
    rw [hz]
    split_ifs <;> grind
  rw [Pi.add_apply,Finset.sum_apply,Finset.sum_congr rfl he,Finset.sum_add_distrib,
    Triangle.signal_rank,Triangle.signal_rank]
  by_cases ia : i = a
  · subst i
    simp [bitsOf,binaryEmbed,hab.ne,Ne.symm hab.ne,hi]; split <;> simp
  by_cases ib : i = b
  · subst i
    simp [bitsOf,binaryEmbed,hab.ne,Ne.symm hab.ne,hi]; split <;> simp
  simp [bitsOf,binaryEmbed,ia,ib,Ne.symm ia,Ne.symm ib]

theorem total_bits (S : Finset I) :
    total k (sig (bitsOf k S)) = -(S.card.choose 2 : ℕ) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : (sig (bitsOf k ∅) : Piv) = 0 := by
      funext u
      obtain ⟨a,b,h,rfl⟩ := Triangle.covers u
      simp [Triangle.signal_rank,bitsOf,binaryEmbed]
    simp [he]
  | @insert i S hi ih =>
    rw [insert_eq k S i hi,map_add,map_sum,ih,Finset.card_insert_of_notMem hi,
      Nat.choose_succ_succ,Nat.choose_one_right]
    have he (j : I) (hj : j ∈ S) := total_edge k i j (by grind)
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
    ring

def ones (s : Secret k) : Finset I := Finset.univ.filter fun i ↦ s i

theorem weight_eq (s : Secret k) :
    mass k s = ((ones k s).card : R) := by
  simp [mass,ones,binaryEmbed]

theorem total_eq (s : Secret k) :
    total k (sig s) = -((ones k s).card.choose 2 : ℕ) := by
  have he : bitsOf k (ones k s) = s := by funext i; simp [bitsOf,ones]
  simpa only [he] using total_bits k (ones k s)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
