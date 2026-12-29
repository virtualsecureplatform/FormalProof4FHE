import FormalProof4FHE.LWE.GSWOneCircularSeedSubsetExtension

/-! # Signed images of a designated set of columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows)
open RoundTriangle (Report maskWidth tail)
open VectorOnly (useRange)

open GSWQuadraticPreimageGSW
open TableSeed (penalty)
open Recycle (mix)
open UpperChoice (Coins)
open ResidueChoice (rateGood)

/-! ## Column signs and simultaneous additive automorphisms -/

section

variable {G : Type} {n a b m : ℕ}
local notation "Partition" => (Fin a ⊕ Fin b) ≃ Fin n
local notation "C" r:arg => Recycle.Coins r m
local notation "Seed" r:arg => Recycle.Table G r
local notation "Out" => Recycle.Table G m

variable [AddCommGroup G] [SampleableType G]

def signed (f : G ≃+ G) (t : Fin a → Bool) (X : Seed a) : Seed a :=
  fun i ↦ if t i then -(f (X i)) else f (X i)

def flip (t : Fin a → Bool) : Equiv.Perm (C a) where
  toFun c j i := if t i then !(c j i) else c j i
  invFun c j i := if t i then !(c j i) else c j i
  left_inv c := funext fun j ↦ funext fun i ↦ by cases h : t i <;> simp [h]
  right_inv c := funext fun j ↦ funext fun i ↦ by cases h : t i <;> simp [h]

def transport (f : G ≃+ G) (t : Fin a → Bool) (X : Seed a) : Equiv.Perm Out :=
  Equiv.piCongrRight fun _ ↦ f.toEquiv.trans
    (Equiv.subRight (∑ i, if t i then f (X i) else 0))

omit [SampleableType G] in
theorem action (f : G ≃+ G) (t : Fin a → Bool) (X : Seed a) (c : C a) :
    mix (signed f t X) c = transport f t X (mix X (flip t c)) := by
  funext j
  change (∑ i, if c j i then signed f t X i else 0) =
    f (∑ i, if flip t c j i then X i else 0) - ∑ i, if t i then f (X i) else 0
  rw [map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hi : t i <;> cases hj : c j i <;> simp [flip,signed,hi,hj]

theorem signed_le (f : G ≃+ G) (t : Fin a → Bool) (X : Seed a) :
    penalty m (signed f t X) ≤ penalty m X := by
  let g := transport (m := m) f t X
  have hu := evalDist_map_bijective_uniform_cross Out g g.bijective
  have ht : evalDist (g <$> (mix X <$> ($ᵗ C a))) =
      evalDist (mix (signed f t X) <$> ($ᵗ C a)) := by
    rw [Functor.map_map,map_eq_bind_pure_comp,
      ← evalDist_bind_bijective_uniform_cross (flip t) (flip t).bijective]
    simp only [map_eq_bind_pure_comp,Function.comp_def,action,g]
  have hv := tvDist_map_le g (mix X <$> ($ᵗ C a)) ($ᵗ Out)
  unfold tvDist at hv
  rw [hu,ht] at hv
  exact hv

def Contains (X : Seed a) (Y : Seed n) (b : ℕ) :=
  ∃ (e : (Fin a ⊕ Fin b) ≃ Fin n) (f : G ≃+ G) (t : Fin a → Bool), take e Y = signed f t X

omit [SampleableType G] in
theorem direct (e : Partition) (X : Seed a) (Y : Seed n) (h : take e Y = X) :
    Contains X Y b := by
  refine ⟨e,AddEquiv.refl G,fun _ ↦ false,?_⟩
  rw [h]
  rfl

theorem compare {X : Seed a} {Y : Seed n} (h : Contains X Y b) :
    penalty m Y ≤ penalty m X := by
  obtain ⟨e,f,t,he⟩ := h
  refine (extend e Y).trans ?_
  rw [he]
  exact signed_le f t X

end

/-! ## Average errors using a designated selection of input columns -/

section

variable {p h v d n a b M : ℕ} [NeZero p] [NeZero h] [NeZero v]
local notation "Partition" => (Fin a ⊕ Fin b) ≃ Fin n
local notation "Vec" => Recycle.Vec v d
local notation "Col" => Recycle.Col v d
local notation "Small" => Recycle.Table (Recycle.Vec v d) n
local notation "Mask" => Recycle.Table (Recycle.Vec p d) n
local notation "Source" => BatchTranscript (ZMod p) d n
local notation "Base" => BatchTranscript (ZMod v) d n
local notation "cost" X:arg => Recycle.cost a M (Fintype.card X)
local notation "aug" Y:arg => Recycle.pack.symm (NativeTriangle.down v Y)

theorem mask_mean (hp : p = v*h) (e : Partition) :
    (𝔼 A : Mask, penalty M (take e (TableSeed.digits v A))) ≤ cost Vec := by
  rw [NativeTriangle.split_masks hp]
  refine Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_
  have he (L : Small) : TableSeed.digits v (place p L X) = L := by
    have hx := NativeTriangle.down_real hp (fun _ ↦ false) L X 0
    exact congrArg (fun Y : Base ↦ rows.symm Y.1) hx
  simp only [he]
  exact bound e

theorem table_mean (hp : p = v*h) (e : Partition) :
    (𝔼 X : Source, penalty M (take e (aug X))) ≤ cost Col := by
  rw [NativeTriangle.split_table hp]
  refine Finset.expect_le Finset.univ_nonempty fun Y _ ↦ ?_
  simp only [NativeTriangle.down_merge hp]
  rw [Fintype.expect_equiv Recycle.pack.symm _ (fun A ↦ penalty M (take e A)) (fun _ ↦ rfl)]
  exact bound e

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
