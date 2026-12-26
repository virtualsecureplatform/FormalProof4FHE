import FormalProof4FHE.LWE.GSWOneCircularNativeJointCounting

/-! # Corrections by translations of product masks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeJoint
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit

open NativeHints (record reserve)
open NativeSketch (centered)

/-! ## Invisible mask translations supported on the selected product columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
variable (T : Finset (Fin (dimension k)))
open NativeClique (correction)
open NativeSketch (residual)

/-- Only the mask directions parallel to the product corrections will be charged. -/
noncomputable def space : Submodule R Body :=
  Submodule.span R (Set.range (correction k T))

local notation "V" => (space k T)
local notation "Rows" => Fin (dimension k) → (space k T)

noncomputable def answer (s : Ks) : V :=
  ⟨correction k T s,Submodule.subset_span ⟨s,rfl⟩⟩

noncomputable def mask : (Rows) →+ Mask where
  toFun X := Matrix.of (fun i c ↦ (X i).val c)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem binary_mix (s : Ks) (X : Rows) :
    binaryEmbed s ᵥ* mask k T X = (mix s X).val := by
  change _ = (space k T).subtype (∑ i, if s i then X i else 0)
  rw [map_sum]
  funext c
  simp only [Matrix.vecMul,dotProduct,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [binaryEmbed,h]
  rfl

def Invisible (f : ViewObserver k) (b : Body) (H : AddSubgroup (Rows)) :=
  ∀ X ∈ H, ∀ A, centered k f b (A + mask k T X) = centered k f b A

theorem shift (p : Pos) (f : ViewObserver k) (b : Body) (H : AddSubgroup (Rows))
    (h : Invisible k T f b H) (s : Ks) (v : Body) (y : V) (hy : y ∈ fibre H s) :
    residual k p f s (v+y.val) b b = residual k p f s v b b := by
  obtain ⟨X,hX,rfl⟩ := AddSubgroup.mem_map.mp hy
  rw [NativeSketch.residual_eq,NativeSketch.residual_eq,← binary_mix]
  apply congrArg (expectation _)
  funext e
  refine Fintype.expect_equiv (Equiv.addRight (mask k T X)) _ _ (fun A ↦ ?_)
  rw [show Equiv.addRight (mask k T X) A = A + mask k T X from rfl,
    Matrix.vecMul_add,add_right_comm (binaryEmbed s ᵥ* A)
    (binaryEmbed s ᵥ* mask k T X) v,add_assoc (binaryEmbed s ᵥ* A) v,
    add_right_comm A (mask k T X),h X hX]

end

/-! ## All public rows, direct controls and relative product masks remain visible -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
variable (T : Finset (Fin (dimension k)))
local notation "Rows" => Fin (dimension k) → (space k T)
open NativeClique (correction)
open NativeSketch (residual)

open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Column" => Fin (count k)
local notation "gshape" => shape (native k) N (publicSamples k)

theorem unchanged (X : Rows) (u : Pos) (c : Column)
    (h : ∀ s, ¬NativeClique.selected k T s (gshape c)) :
    mask k T X u c = 0 := by
  change (X u).val c = 0
  refine Submodule.span_induction (p := fun y _ ↦ y c = 0) ?_ rfl ?_ ?_ (X u).property
  · rintro _ ⟨s,rfl⟩
    simp [NativeClique.correction,h s]
  · intro x y _ _ hx hy
    simp [hx,hy]
  intro a x _ hx
  simp [hx]

theorem public_eq (X : Rows) (u : Pos) (i : Fin pub) :
    mask k T X u (row i) = 0 := by
  apply unchanged
  intro s
  simp [NativeClique.selected,shape,GSWMixedRandomization.jointShape,publicColumn]

theorem direct (X : Rows) (u i : Pos) (d : Fin Wg) :
    mask k T X u (levelRow k (i,0) d) = 0 := by
  apply unchanged
  intro s
  simp [NativeClique.selected,levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,selfKeyPosition_selfKeyColumn]

theorem other (X : Rows) (u i j : Pos) (d : Fin Wg)
    (h : ¬(i ≠ j ∧ i ∈ T ∧ j ∈ T)) :
    mask k T X u (levelRow k (i,j.succ) d) = 0 := by
  apply unchanged
  intro s
  have ht : ¬ NativeClique.selected k T s (.quadratic i j) :=
    fun h' ↦ h ⟨h'.1,h'.2.1,h'.2.2.1⟩
  simpa [levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,selfKeyPosition_selfKeyColumn] using ht

theorem term (s : Ks) (i j : Pos) (d : Fin Wg) :
    correction k T s (levelRow k (i,j.succ) d) =
      if NativeClique.selected k T s (.quadratic i j) then (2:R)^d.val else 0 := by
  simp [NativeClique.correction,levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,selfKeyPosition_selfKeyColumn,
    GSWMixedStoredView.weight,GSWMixedRandomization.jointWeight,
    GSWBinaryRandomization.selfKeyWeight,TFHE.Gadget.Base.gadget]
  rfl

theorem relative (X : Rows) (u i j : Pos) (d e : Fin Wg) :
    (2:R)^e.val * mask k T X u (levelRow k (i,j.succ) d) =
      (2:R)^d.val * mask k T X u (levelRow k (j,i.succ) e) := by
  let a : Column := levelRow k (i,j.succ) d
  let b : Column := levelRow k (j,i.succ) e
  let P := fun y : Body ↦ (2:R)^e.val * y a = (2:R)^d.val * y b
  change P (X u).val
  refine Submodule.span_induction (p := fun y _ ↦ P y) ?_ ?_ ?_ ?_ (X u).property
  · rintro _ ⟨s,rfl⟩
    have he : NativeClique.selected k T s (.quadratic i j) ↔
        NativeClique.selected k T s (.quadratic j i) := by
      simp only [NativeClique.selected,ne_comm (a := i) (b := j)]
      tauto
    unfold P a b
    rw [term,term]
    simp only [he]
    split <;> ring
  · simp [P]
  · intro x y _ _ hx hy
    simp only [P,Pi.add_apply,mul_add] at *
    rw [hx,hy]
  intro r x _ hx
  simp only [P,Pi.smul_apply,smul_eq_mul] at *
  rw [mul_left_comm,hx,mul_left_comm]

end

/-! ## An affine description of the visible response at each fixed body -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
variable (T : Finset (Fin (dimension k)))
local notation "Rows" => Fin (dimension k) → (space k T)
local notation "Tag" => NativeHints.Label k T
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
open NativeClique (correction)
open NativeSketch (residual)

/-- The same bounded collection of affine shifts suffices for every pivot.
The exceptional set, labels and shifts may all depend on the response. -/
def Described (f : ViewObserver k) (C : Phase) (b : Body) :=
  ∃ (E : Finset Ks), E.card ≤ 2^(N-k) ∧
    ∃ (L : Type) (_ : Fintype L), 2 * Fintype.card L ≤ NativeHints.budget k ∧
      ∃ (a : Ks → L) (A : L → Mask) (v : L → Body), ∀ s, s ∉ E → ∀ p,
        residual k p f s (C s) b b =
          residual k p f s (binaryEmbed s ᵥ* A (a s) + v (a s)) b b

theorem zero_description (hr : reserve k ≤ N) (f : ViewObserver k) (b : Body) :
    Described k f (fun _ ↦ 0) b := by
  refine ⟨∅,by simp,NativeHints.Label k Finset.univ,inferInstance,
    NativeHints.labels_fit k Finset.univ (by simpa using hr),record k Finset.univ,
    fun _ ↦ 0,fun _ ↦ 0,?_⟩
  simp

theorem description (hx : N+1 ≤ 2^k) (f : ViewObserver k) (b : Body)
    (H : AddSubgroup (Rows)) (h : Invisible k T f b H) {r : ℕ}
    (hr : reserve k + r + k ≤ T.card) (hi : H.index ≤ 2^(r*(N-k+1))) :
    Described k f Q b := by
  rw [pow_mul] at hi
  have hj := few_bad H (q := modulus k) ⟨width k,by unfold modulus; rfl⟩ hi
  obtain ⟨z,j,hz⟩ := cover (2^r) k H (by positivity) (answer k T)
  obtain ⟨A,v,hA⟩ := NativeClique.affine k T T (fun _ ↦ false)
    ⟨Finset.Subset.refl _,fun _ _ _ _ ↦ rfl⟩
  have he (s : Ks) : Parity.combine s (fun _ ↦ false) = s := by
    funext i
    simp [Parity.combine]
  simp_rw [he] at hA
  let L := Fin (2^r*(N+1))
  have hl : Fintype.card L ≤ 2^(r+k) := by
    rw [pow_add,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hx
  have hc := NativeHints.extra_fit k T (l := 0) (b := r+k) (by omega) L hl
  simp only [pow_zero,one_mul] at hc
  refine ⟨_,hj,Tag × L,inferInstance,hc,fun s ↦ (record k T s,j s),
    fun a ↦ A a.1,fun a ↦ v a.1 - (z a.2).val,?_⟩
  intro s hs p
  have ht := shift k T p f b H h s (Q s) _ (hz s hs)
  change residual k p f s (Q s + (correction k T s - (z (j s)).val)) b b = _ at ht
  rw [← add_sub_assoc,hA,add_sub_assoc] at ht
  exact ht.symm

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeJoint
