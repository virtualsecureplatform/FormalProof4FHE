import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleGame

/-! # The image of the randomization is exactly the cycles' span -/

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

variable (A : Anchors (dimension k))

theorem resolve (z : Piv) :
    ∃ f : J → Piv, reduce k A z = ∑ u, f u ∧ ∀ u, Three k A (f u) := by
  let f := fun u : J ↦ reduce k A ((-z u).val • (sig (Orbit.two u)))
  refine ⟨f,?_,?_⟩
  · exact (congrArg (reduce k A) (Orbit.generated z)).symm.trans (map_sum _ _ _)
  intro u
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
  have he : Orbit.two (Triangle.rank i j h) = pairBits k i j := by
    funext t; simp [Orbit.two,Half.pair_rank,pairBits]
  rw [show f (Triangle.rank i j h) =
      (-z (Triangle.rank i j h)).val • reduce k A (edge k i j) by
        unfold f edge; rw [he,map_nsmul]]
  rw [← Nat.cast_smul_eq_nsmul R]
  exact decompose k A i j h.ne _

def Neutral (z : Piv) : Prop := degrees k z = 0 ∧ total k z = 0

theorem square_neutral (i j : I) (h : Distinct k A i j) : Neutral k (square k A i j) := by
  obtain ⟨hp,_,_,hq,hij⟩ := h
  constructor
  · funext t
    simp only [square,edge,map_add,map_sub,Pi.add_apply,Pi.sub_apply,
      pair_degree k _ _ hp,pair_degree k _ _ hij,pair_degree k _ _ hq.symm,
      pair_degree k _ _ A.pq,Pi.zero_apply]
    ring
  rw [square,map_add,map_sub,map_sub,total_edge k _ _ hp,total_edge k _ _ hij,
    total_edge k _ _ hq.symm,total_edge k _ _ A.pq]
  ring

theorem single_neutral (w : Piv) (hw : Single k A w) : Neutral k w := by
  rcases hw with rfl|⟨i,j,a,h,rfl⟩
  · simp [Neutral]
  have h₁ := square_neutral k A i j h
  rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
  simp only [Neutral,map_nsmul,h₁.1,h₁.2,smul_zero,and_self]

theorem reduce_neutral (z : Piv) : Neutral k (reduce k A z) := by
  obtain ⟨f,hf,ht⟩ := resolve k A z
  have hn (u : J) : Neutral k (f u) := by
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := ht u
    have hu := single_neutral k A
    simp [he,Neutral,(hu _ ha).1,(hu _ ha).2,(hu _ hb).1,(hu _ hb).2,
      (hu _ hc).1,(hu _ hc).2]
  rw [hf,Neutral,map_sum,map_sum]
  exact ⟨Finset.sum_eq_zero (fun i _ ↦ (hn i).1),Finset.sum_eq_zero (fun i _ ↦ (hn i).2)⟩

theorem fixed (z : Piv) (hz : Neutral k z) : reduce k A z = z := by
  change z + (∑ i, degrees k z i • spoke k A i) - total k z • root k A = z
  simp [hz.1,hz.2]

theorem image (hk : 7 ≤ k) (w : Piv) :
    (∃ z, project k z = w) ↔ Neutral k w := by
  rw [project,dite_eq_left hk]
  exact ⟨by rintro ⟨z,rfl⟩; exact reduce_neutral _ _ _,fun h ↦ ⟨w,fixed k _ w h⟩⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
