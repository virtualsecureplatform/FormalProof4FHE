import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedProbability

/-! # Choosing disjoint pairs from the secret using only their parities -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

theorem halves : H + H = N := by
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,depth]
  ring

def sides : Fin (H) ⊕ Fin (H) ≃ Fin N := finSumFinEquiv.trans (finCongr (halves k))

def slot (i : Fin d) (j : Fin (w)) : Fin (H) := finProdFinEquiv (i,j)

def available (z : Z) (i : Fin d) := ∃ j, z (slot k i j) = true
def ready (z : Z) := ∀ i, available k z i

noncomputable def choice (z : Z) (i : Fin d) : Fin (w) :=
  if h : available k z i then h.choose else ⟨0,by unfold scale; positivity⟩

noncomputable def chosen (z : Z) (i : Fin d) := slot k i (choice k z i)

theorem injective (z : Z) : Function.Injective (chosen k z) := by
  intro i j h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem opposite (z : Z) (h : ready k z) (i : Fin d) : z (chosen k z i) = true := by
  unfold chosen choice
  rw [dite_eq_left (h i)]
  exact (h i).choose_spec

theorem space : d ≤ H := by
  exact Nat.le_mul_of_pos_right _ (by unfold scale; positivity)

def order0 : Fin d ⊕ Fin (H-d) ≃ Fin (H) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (space k)))

theorem order_exists (z : Z) : ∃ p : Equiv.Perm (Fin (H)),
    ∀ i, p (order0 k (inl i)) = chosen k z i :=
  Equiv.Perm.exists_extending_pair _ _ ((order0 k).injective.comp Sum.inl_injective) (injective k z)

noncomputable def order (z : Z) := (order0 k).trans (order_exists k z).choose

theorem order_left (z : Z) (i : Fin d) : order k z (inl i) = chosen k z i :=
  (order_exists k z).choose_spec i

def rest : Fin (H-d) ⊕ Fin (H) ≃ Fin (N-d) :=
  finSumFinEquiv.trans (finCongr (by have := halves k; have := space k; omega))

noncomputable def layout (z : Z) : LayoutAt depth k :=
  (Equiv.sumCongr (Equiv.refl _) (rest k).symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (order k z) (Equiv.refl _)).trans (sides k)))

noncomputable def orient (z : Z) (b : B) (a : A) := Restriction.join (order k z) Bool (a,b)

def pack (z x : Z) : Secret k :=
  Restriction.join (sides k) Bool (x,fun j ↦ z j ^^ x j)

noncomputable def key (z : Z) (b : B) (a : A) := pack k z (orient k z b a)

def splitKey : Z × Z ≃ Secret k where
  toFun x := pack k x.1 x.2
  invFun s :=
    let v := (Restriction.join (sides k) Bool).symm s
    (fun j ↦ v.2 j ^^ v.1 j,v.1)
  left_inv x := by
    simp only [pack,Equiv.symm_apply_apply]
    simp
  right_inv s := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (Restriction.join (sides k) Bool).surjective s
    simp only [pack,Equiv.symm_apply_apply]
    simp

theorem average (f : Secret k → ℝ) :
    (𝔼 s, f s) = 𝔼 z, 𝔼 b, 𝔼 a, f (key k z b a) := by
  rw [← Fintype.expect_equiv (splitKey k) (fun x ↦ f (pack k x.1 x.2)) f (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro z _
  rw [← Fintype.expect_equiv (Restriction.join (order k z) Bool)
    (fun x ↦ f (key k z x.2 x.1)) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
