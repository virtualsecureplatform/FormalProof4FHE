import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBalancedGame

/-! # Removing one edge by a local change that preserves every vertex sum -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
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

theorem entry_eq (z : Piv) (i j : I) :
    entry z i j = if h : i ≠ j then z (Triangle.slot i j h) else 0 := by
  unfold Orbit.scalar
  rfl

theorem symmetric (z : Piv) (i j : I) : entry z i j = entry z j i := by
  rw [entry_eq,entry_eq]
  by_cases h : i = j
  · subst j; rfl
  rw [dite_eq_left h,dite_eq_left (Ne.symm h)]
  unfold Triangle.slot
  congr 2 <;> first | exact min_comm _ _ | exact max_comm _ _

def edge (i j : I) : Piv := sig (pairBits k i j)

theorem supported (i j a b : I) (h : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i))) :
    entry (edge k i j) a b = 0 := by
  rw [edge,Orbit.scalar_signal]
  have hh : (Restriction.hidden E (pairBits k i j) : V) = binaryEmbed (pairBits k i j) := rfl
  rw [hh]
  by_cases he : b = a
  · simp [he]
  have hn : ¬(a = i ∨ a = j) ∨ ¬(b = i ∨ b = j) := by grind
  rcases hn with hn|hn <;> simp [he,binaryEmbed,pairBits,hn]

structure Anchors (n : ℕ) where
  p : Fin n
  q : Fin n
  r : Fin n
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r

variable (A : Anchors (dimension k))

def Far (i j : I) : Prop :=
  i ≠ j ∧ i ≠ A.p ∧ j ≠ A.p ∧ ¬(i = A.q ∧ j = A.r) ∧ ¬(i = A.r ∧ j = A.q)

def trade (i j : I) : Piv :=
  edge k i j - edge k i A.p - edge k j A.p + edge k A.p A.q +
    edge k A.p A.r - edge k A.q A.r

theorem balanced (i j : I) (h : Far k A i j) : degrees k (trade k A i j) = 0 := by
  funext t
  simp only [trade,edge,map_add,map_sub,Pi.add_apply,Pi.sub_apply,
    pair_degree k i j h.1,pair_degree k i A.p h.2.1,pair_degree k j A.p h.2.2.1,
    pair_degree k _ _ A.pq,pair_degree k _ _ A.pr,pair_degree k _ _ A.qr,Pi.zero_apply]
  ring

theorem value_trade (i j a b : I) (h : Far k A a b) :
    entry (trade k A i j) a b = entry (edge k i j) a b := by
  rw [entry_eq,entry_eq,dite_eq_left h.1,dite_eq_left h.1]
  have hh (x y : I) (he : ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))) :
      edge k x y (Triangle.slot a b h.1) = 0 := by
    simpa only [entry_eq,dite_eq_left h.1] using supported k x y a b he
  unfold Far at h
  simp only [trade,Pi.sub_apply,Pi.add_apply,hh i A.p (by grind),hh j A.p (by grind),
    hh A.p A.q (by grind),hh A.p A.r (by grind),hh A.q A.r (by grind),sub_zero,add_zero]

def correct (z : Piv) (i j : I) : Piv := (entry z i j).val • trade k A i j

theorem corrected (z : Piv) (i j : I) (hi : Far k A i j) (a b : I) (ha : Far k A a b) :
    entry (z + correct k A z i j) a b =
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 0 else entry z a b := by
  have hc : entry (correct k A z i j) a b = entry z i j * entry (trade k A i j) a b := by
    rw [entry_eq,entry_eq k (trade k A i j),dite_eq_left ha.1,dite_eq_left ha.1]
    change (entry z i j).val • (trade k A i j (Triangle.slot a b ha.1)) = _
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val]
  rw [Orbit.scalar_add,hc,value_trade k A i j a b ha]
  have he : entry (edge k i j) i j = -1 := by
    rw [edge,entry_eq,dite_eq_left hi.1,Triangle.signal_slot]
    simp [binaryEmbed,pairBits]
  split
  next h =>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [he]
    rw [symmetric k z,symmetric k (edge k _ _),he]; ring
  next h => simp [supported k i j a b h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
