import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleDrift

/-! # Express each projected pair using at most three unit cycles -/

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


variable (F : Edges k → ℝ) {δ : ℝ} (hk : 7 ≤ k)
    (hd : 0 ≤ δ) (h : ∀ p z, |F (z + direction k p) - F z| ≤ δ)

include hk hd h in
theorem edge_bound (i j : I) (hij : i ≠ j) (z : Piv) :
    |F (z + project k (edge k i j)) - F z| ≤ δ+δ+δ := by
  let A := anchors k hk
  have hz : |F (z+0) - F z| ≤ δ+δ+δ := by simp; positivity
  have hs (u v : I) (hu : u ≠ A.p) (hv : v ≠ A.p) (hq : v ≠ A.q)
      (he : u ≠ v) (x : Piv) : |F (x + square k A u v) - F x| ≤ δ := by
    by_cases ht : u = A.q
    · subst u
      simpa [square,edge_comm k A.q A.p] using hd
    have hd' : direction k (u,v) = square k A u v := by
      rw [direction,dite_eq_left hk,ite_eq_left (show Distinct k A u v from ⟨hu,ht,hv,hq,he⟩)]
    rw [← hd']
    exact h _ _
  have hp (u v : I) (hu : u ≠ A.p) (hv : v ≠ A.p) (hq : v ≠ A.q)
      (he : u ≠ v) : |F (z + reduce k A (edge k u v)) - F z| ≤ δ+δ+δ := by
    let a := square k A u v
    let b := square k A v A.r
    let c := square k A A.r v
    have ha := hs u v hu hv hq he z
    rw [reduce_edge k A u v he,spoke,spoke,ite_eq_right hu,ite_eq_right hv,root]
    by_cases hr : v = A.r
    · subst v
      apply le_trans _ (show δ ≤ δ+δ+δ by linarith)
      convert ha using 4
      rw [square,edge_comm k A.r A.p]
      abel
    have heq : edge k u v - edge k u A.p - edge k v A.p +
        (edge k A.p A.q + edge k A.p A.r - edge k A.q A.r) = a+b-c := by
      unfold a b c square
      rw [edge_comm k A.r v,edge_comm k A.r A.p]
      abel
    rw [heq,← add_sub_assoc,← add_assoc]
    have hb := hs v A.r hv A.pr.symm A.qr.symm hr (z+a)
    have hc := hs A.r v A.pr.symm hv hq (Ne.symm hr) (z+a+b-c)
    change |F (z+a+b-c+c) - F (z+a+b-c)| ≤ δ at hc
    rw [sub_add_cancel,abs_sub_comm] at hc
    apply (abs_sub_le _ (F (z+a+b)) _).trans
    have ht := (abs_sub_le (F (z+a+b)) (F (z+a)) (F z)).trans (add_le_add hb ha)
    linarith
  rw [project,dite_eq_left hk]
  change |F (z + reduce k A (edge k i j)) - F z| ≤ _
  by_cases hi : i = A.p
  · subst i
    rw [reduce_edge k A _ _ hij,edge_comm k A.p j]
    simpa [spoke,hij.symm] using hz
  by_cases hj : j = A.p
  · subst j
    rw [reduce_edge k A _ _ hij]
    simpa [spoke,hi] using hz
  by_cases hq : j = A.q
  · rw [edge_comm]
    exact hp j i hj hi (by grind) hij.symm
  exact hp i j hi hj hq hij

include hk hd h in
theorem atom_bound (u : J) (z : Piv) :
    |F (z + project k (atom k u)) - F z| ≤ δ+δ+δ := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  have he : Orbit.two (Triangle.rank i j hij) = pairBits k i j := by
    funext t; simp [Orbit.two,Half.pair_rank,pairBits]
  rw [atom,he]
  exact edge_bound k F hk hd h i j hij.ne z

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
