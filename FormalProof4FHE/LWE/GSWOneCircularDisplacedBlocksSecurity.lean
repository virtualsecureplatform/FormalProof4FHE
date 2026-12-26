import FormalProof4FHE.LWE.GSWOneCircularDisplacedBlocksClasses

/-! # Body-dependent control blocks and their aggregate coordinates -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedBlocks

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small Mixture)
open StoredParity.Circuit
open NativeHints (response)
open NativeFixedBody (test uniform patch)
open NativeTag (OnMasks)
open NativeSketch (centered)
open NativeBlock (Apart Consistent Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalDepth (change_test costAt residue translate total collect comparison)
open Tangent.Clique.Direct.Reorder.Block (cubic)

/-! ## Security for common effects of control translations -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.Reorder.Block (fits)

theorem patterns {χ : ∀ i, ProbComp (ZMod (modulus i))} {D : ℕ → ℕ}
    (hp : Priced χ D) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (h : ∀ᶠ i in atTop, ∀ b, ∃ T, D i ≤ T.card ∧ Patterns i (J.eval i) (f i) b T) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (χ i) (f i))) := by
  refine secure hp P J f hf ?_
  filter_upwards [h] with i hi
  intro b
  obtain ⟨T,ht,ha⟩ := hi b
  exact cover i _ b T ht ha

/-- After fixing the body one may choose a different block, and a different
partition of the controls in the block, for each body. -/
def Grouped (D : ℕ → ℕ) (a : ℕ) (f : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∀ b, ∃ T, D i ≤ T.card ∧ Classes i a (f i) b T

theorem grouped {χ : ∀ i, ProbComp (ZMod (modulus i))} {D : ℕ → ℕ}
    (hp : Priced χ D) (P : Polynomial ℕ) (a : ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Grouped D a f) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (χ i) (f i))) := by
  refine patterns hp P ((size+1)^a) f
    (Eventually.of_forall fun i ↦ NativeTag.onMasks i _ (hf i)) ?_
  filter_upwards [h] with i hi
  intro b
  obtain ⟨T,ht,ha⟩ := hi b
  refine ⟨T,ht,?_⟩
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact patterns_of_classes i _ b T ha

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (a : ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Grouped (fun i ↦ dimension (atRoot i)) a f) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  grouped (native_price dimension (fun _ ↦ le_rfl) hl) P a f hf h

theorem smaller (hl : Hard cubic) (P : Polynomial ℕ) (a : ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : Grouped (fun i ↦ cubic (atRoot i)) a f) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) :=
  grouped (native_price cubic fits hl) P a f hf h

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ (P : Polynomial ℕ) (a : ℕ) (f : ∀ i, ViewObserver i),
        Small f P → Grouped D a f →
        negligible (fun i ↦ ENNReal.ofReal
          (advantage (native i) (dimension i) (publicSamples i) (IntervalCover.noise i) (f i))) := by
  obtain ⟨D,hD⟩ := IntervalDepth.growing hl
  exact ⟨D,hD,grouped (interval_price hD)⟩

end

/-! ## Keeping the sum of the omitted mask entries -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open PairedGadget (direction)
local notation "Z" => ZMod (modulus k)

def Selects (T : Cells) (u : Pos → Pos) := ∀ j ∈ T, u j ∈ T ∧ j ≠ u j

/-- Read one level-zero coefficient from a product column of control j. -/
def coordinate (u : Pos → Pos) (A : Mask) (j : Pos) : Z :=
  A (u j) (levelRow k (j,(u j).succ) ⟨0,by change 0 < (k+1)^2; positivity⟩)

theorem coordinate_shift (T : Cells) (u : Pos → Pos) (hu : Selects k T u)
    (A : Mask) (j i : Pos) (hi : i ∈ T) :
    coordinate k u (A + direction k T j) i =
      coordinate k u A i + (if j = i then 1 else 0) := by
  obtain ⟨ht,hn⟩ := hu i hi
  let l : Fin (TFHE.Gadget.Base.Parameters.levels (native k)) :=
    ⟨0,by change 0 < (k+1)^2; positivity⟩
  change coordinate k u A i + direction k T j (u i) (levelRow k (i,(u i).succ) l) = _
  apply congrArg (coordinate k u A i + ·)
  change (match NativePad.field k (levelRow k (i,(u i).succ) l) with
    | none => (0:Z)
    | some (a,v,e) =>
      if a = j ∧ (Fin.cases none some v : Option (Pos)) = some (u i) ∧ u i ∈ T ∧ j ≠ u i
      then (2:Z)^e.val else 0) = _
  rw [NativePad.field_level]
  by_cases he : j = i
  · subst j
    simp [l,ht,hn]
  simp [Ne.symm he,he]

def residual (T : Cells) (u : Pos → Pos) (A : Mask) : Mask :=
  A - ∑ j ∈ T, coordinate k u A j • direction k T j

def aggregate (T : Cells) (u : Pos → Pos) (A : Mask) : Z :=
  ∑ j ∈ T, coordinate k u A j

theorem residual_shift (T : Cells) (u : Pos → Pos) (hu : Selects k T u)
    (A : Mask) (j : Pos) (hj : j ∈ T) :
    residual k T u (A + direction k T j) = residual k T u A := by
  have h : (∑ i ∈ T, coordinate k u (A + direction k T j) i • direction k T i) =
      (∑ i ∈ T, coordinate k u A i • direction k T i) + direction k T j := by
    simp_rw [Finset.sum_congr (s₁ := T) rfl (fun i hi ↦
      congrArg (fun z : Z ↦ z • direction k T i) (coordinate_shift k T u hu A j i hi))]
    simp [add_smul,Finset.sum_add_distrib,ite_smul,hj]
  rw [residual,h,residual]
  abel

theorem aggregate_shift (T : Cells) (u : Pos → Pos) (hu : Selects k T u)
    (A : Mask) (j : Pos) (hj : j ∈ T) :
    aggregate k T u (A + direction k T j) = aggregate k T u A + 1 := by
  unfold aggregate
  rw [Finset.sum_congr (s₁ := T) rfl (coordinate_shift k T u hu A j)]
  simp [Finset.sum_add_distrib,hj]

theorem Same.multiple {f : ViewObserver k} {b : Body} {u v : Mask}
    (h : Same k f b u v) (z : Z) : Same k f b (z • u) (z • v) := by
  have hn (n : ℕ) : Same k f b (n • u) (n • v) := by
    induction n with
    | zero => simp only [zero_smul]; exact fun _ ↦ rfl
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul]
      exact Same.add k ih h
  rw [← ZMod.natCast_zmod_val z,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  exact hn _

/-- An observer can use all bodies, the entire residual mask and the sum
of the selected coordinates. The representation need not be efficient. -/
def Reads (f : ViewObserver k) (b : Body) (T : Cells) (u : Pos → Pos) :=
  ∀ A B, residual k T u A = residual k T u B →
    aggregate k T u A = aggregate k T u B → response k f A b = response k f B b

theorem normalize (f : ViewObserver k) (b : Body) (T : Cells) (u : Pos → Pos)
    (r : Mask) (h : ∀ j ∈ T, Same k f b (direction k T j) r) (A : Mask) :
    response k f A b = response k f (residual k T u A + aggregate k T u A • r) b := by
  have hs := sum_same k T (fun j ↦ coordinate k u A j • direction k T j)
    (fun j ↦ coordinate k u A j • r)
    (fun j hj ↦ Same.multiple k (h j hj) (coordinate k u A j))
  have he := hs (residual k T u A)
  rw [← Finset.sum_smul] at he
  unfold residual at he
  rw [sub_add_cancel] at he
  exact he

theorem reads_iff (f : ViewObserver k) (b : Body) (T : Cells)
    (u : Pos → Pos) (hu : Selects k T u) :
    Reads k f b T u ↔ Classes k 1 f b T := by
  constructor
  · intro h
    by_cases ht : T.Nonempty
    · obtain ⟨j,hj⟩ := ht
      refine ⟨fun _ ↦ 0,fun _ ↦ direction k T j,?_⟩
      intro i hi A
      apply h
      · rw [residual_shift k T u hu A i hi,residual_shift k T u hu A j hj]
      rw [aggregate_shift k T u hu A i hi,aggregate_shift k T u hu A j hj]
    exact ⟨fun _ ↦ 0,fun _ ↦ 0,fun j hj ↦ (ht ⟨j,hj⟩).elim⟩
  rintro ⟨tag,rep,hr⟩ A B h₁ h₂
  have h (j) (hj : j ∈ T) : Same k f b (direction k T j) (rep 0) := by
    simpa only [Subsingleton.elim (tag j) 0] using hr j hj
  rw [normalize k f b T u _ h A,normalize k f b T u _ h B,h₁,h₂]

theorem residual_zero (T : Cells) (u : Pos → Pos) (hu : Selects k T u)
    (A : Mask) (i : Pos) (hi : i ∈ T) :
    coordinate k u (residual k T u A) i = 0 := by
  have h (j) : coordinate k u (direction k T j) i = if j = i then 1 else 0 := by
    simpa only [zero_add,show coordinate k u 0 i = 0 from rfl] using
      coordinate_shift k T u hu 0 j i hi
  let read : Mask →ₗ[Z] Z :=
    { toFun := fun B ↦ coordinate k u B i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change read (A - ∑ j ∈ T, coordinate k u A j • direction k T j) = 0
  have hr (j) : read (direction k T j) = if j = i then 1 else 0 := h j
  simp only [map_sub,map_sum,map_smul,hr,smul_eq_mul]
  simp [hi,show read A = coordinate k u A i from rfl]

theorem aggregate_secure {χ : ∀ i, ProbComp (ZMod (modulus i))} {D : ℕ → ℕ}
    (hp : Priced χ D) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, ∀ b, ∃ T, D i ≤ T.card ∧
      ∃ u, Selects i T u ∧ Reads i (f i) b T u) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (χ i) (f i))) := by
  refine grouped hp P 1 f hf ?_
  filter_upwards [h] with i hi
  intro b
  obtain ⟨T,ht,u,hu,hr⟩ := hi b
  exact ⟨T,ht,(reads_iff i _ b T u hu).mp hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedBlocks
