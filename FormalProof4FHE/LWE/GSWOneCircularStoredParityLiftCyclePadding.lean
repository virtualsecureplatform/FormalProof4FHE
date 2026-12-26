import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleInsert

/-! # A common offset permits only forward unit steps for every binary secret -/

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


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

def Difference (d : ℕ) (w : Piv) := ∃ u v, Reach T d u ∧ Reach T d v ∧ w = u - v

theorem difference_zero : Difference k 1 0 := by
  obtain ⟨b,_⟩ := direction_zero k
  exact ⟨_,_,reach_step T b,reach_step T b,(sub_self _).symm⟩

theorem difference_step (p : I × I) : Difference k 1 (T p) := by
  obtain ⟨b,hb⟩ := direction_zero k
  exact ⟨_,_,reach_step T p,reach_step T b,by rw [hb,sub_zero]⟩

theorem difference_add {d e : ℕ} {x y : Edges k}
    (hx : Difference k d x) (hy : Difference k e y) : Difference k (d+e) (x+y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,f,hc,hf,rfl⟩ := hy
  exact ⟨_,_,reach_add T ha hc,reach_add T hb hf,by abel⟩

theorem difference_neg {d : ℕ} {x : Edges k}
    (hx : Difference k d x) : Difference k d (-x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨_,_,hb,ha,by abel⟩

set_option maxHeartbeats 450000 in
theorem difference_edge (hk : 7 ≤ k) (i j : I) (hij : i ≠ j) :
    Difference k 3 (project k (edge k i j)) := by
  let A := anchors k hk
  have hz : Difference k 3 0 := by
    simpa using difference_add k (difference_add k (difference_zero k) (difference_zero k))
      (difference_zero k)
  have hs (u v : I) (hu : u ≠ A.p) (hv : v ≠ A.p) (hq : v ≠ A.q)
      (he : u ≠ v) : Difference k 1 (square k A u v) := by
    by_cases ht : u = A.q
    · subst u
      simpa [square,edge_comm k A.q A.p] using difference_zero k
    have hd' : direction k (u,v) = square k A u v := by
      rw [direction,dite_eq_left hk,ite_eq_left (show Distinct k A u v from ⟨hu,ht,hv,hq,he⟩)]
    rw [← hd']
    exact difference_step _ _
  have hp (u v : I) (hu : u ≠ A.p) (hv : v ≠ A.p) (hq : v ≠ A.q)
      (he : u ≠ v) : Difference k 3 (reduce k A (edge k u v)) := by
    let a := square k A u v
    let b := square k A v A.r
    let c := square k A A.r v
    have ha := hs u v hu hv hq he
    rw [reduce_edge k A u v he,spoke,spoke,ite_eq_right hu,ite_eq_right hv,root]
    by_cases hr : v = A.r
    · subst v
      have h := difference_add k (difference_add k ha (difference_zero k)) (difference_zero k)
      rw [add_zero,add_zero] at h
      convert h using 1
      rw [square,edge_comm k A.r A.p]
      abel
    have heq : edge k u v - edge k u A.p - edge k v A.p +
        (edge k A.p A.q + edge k A.p A.r - edge k A.q A.r) = a+b-c := by
      unfold a b c square
      rw [edge_comm k A.r v,edge_comm k A.r A.p]
      abel
    rw [heq,sub_eq_add_neg]
    have hc := difference_add k (difference_add k ha (hs v A.r hv A.pr.symm A.qr.symm hr))
      (difference_neg k (hs A.r v A.pr.symm hv hq (Ne.symm hr)))
    exact hc
  rw [project,dite_eq_left hk]
  change Difference k 3 (reduce k A (edge k i j))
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

theorem difference_atom (hk : 7 ≤ k) (u : J) : Difference k 3 (project k (atom k u)) := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  have he : Orbit.two (Triangle.rank i j hij) = pairBits k i j := by
    funext t; simp [Orbit.two,Half.pair_rank,pairBits]
  rw [atom,he]
  exact difference_edge k hk i j hij.ne

def slots := (dimension k).choose 2 * 3

theorem common (hk : 7 ≤ k) : ∃ a : Piv, ∀ s : Secret k,
    Reach T (slots k) (a + project k (sig s)) := by
  choose u v hu hv he using difference_atom k hk
  refine ⟨∑ i, v i,fun s ↦ ?_⟩
  obtain ⟨S,hS⟩ := sparse k s
  let g := fun i ↦ if i ∈ S then u i else v i
  have hg (i) (_ : i ∈ Finset.univ) : Reach T 3 (g i) := by
    unfold g
    split
    · exact hu i
    exact hv i
  have h := reach_sum T _ _ _ hg
  have heq : ∑ i, g i = (∑ i, v i) + project k (sig s) := by
    have hvv : S = Finset.univ.filter (fun i ↦ i ∈ S) := by ext; simp
    rw [hS,map_sum]
    conv_rhs => rhs; rw [hvv,Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [g,hi,he]
  rw [heq,Finset.card_univ,Fintype.card_fin] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
