import FormalProof4FHE.LWE.GSWOneCircularNativeWordSystems

/-! # Placing a pair of mask words in either order -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeWord (column vector bottom bottom_rep Accurate)
open NativeParity (accept)
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open HelperEntropy (exchange)

section

variable {n m u q r b k w : ℕ}
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "Tickets" => Bits u

def Apart (e f : Sel) := ∀ i l, e i ≠ f l

theorem column_at (j : Pos) (e : Sel) (T : Rows) (x : Tickets) (i : Fin u) :
    column e j T x (e i) j = if x i then T i else 0 := by
  simp only [column,ite_true,vector,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  intro a _ ha
  exact Pi.single_eq_of_ne (e.injective.ne (Ne.symm ha)) _

theorem column_other (j : Pos) (e : Sel) (T : Rows) (x : Tickets)
    (a : Fin n) (c : Pos) (h : ∀ i, a ≠ e i ∨ c ≠ j) :
    column e j T x a c = 0 := by
  by_cases hc : c = j
  · subst c
    simp only [column,ite_true,vector,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne ((h i).resolve_right (not_not.mpr rfl)) _
  simp [column,Ne.symm hc]

/-- The offset accounts for the arbitrary mask translation applied
after the two words are installed. -/
def fill (j : Pos) (e f : Sel) (Z A : Mask) (T : Rows) (x : Tickets) : Rows :=
  fun i ↦ A (e i) j - A (f i) j + (if x i then 0 else T i) + Z (e i) j - Z (f i) j

def install (j : Pos) (e f : Sel) (Z A : Mask) (T : Rows) (x : Tickets) : Mask :=
  A + column e j T x + column f j (fill j e f Z A T x) (fun _ ↦ true)

theorem at_first (j : Pos) (e f : Sel) (h : Apart e f) (Z A : Mask) (T : Rows)
    (x : Tickets) (i : Fin u) :
    install j e f Z A T x (e i) j = A (e i) j + (if x i then T i else 0) := by
  simp only [install,Matrix.add_apply,column_at,
    column_other j f _ _ (e i) j (fun a ↦ Or.inl (h i a)),add_zero]

theorem at_second (j : Pos) (e f : Sel) (h : Apart e f) (Z A : Mask) (T : Rows)
    (x : Tickets) (i : Fin u) :
    install j e f Z A T x (f i) j =
      A (e i) j + (if x i then 0 else T i) + Z (e i) j - Z (f i) j := by
  simp only [install,Matrix.add_apply,column_at,
    column_other j e _ _ (f i) j (fun a ↦ Or.inl (Ne.symm (h a i))),ite_true,fill]
  ring

theorem stationary (j : Pos) (e f : Sel) (Z A : Mask) (T : Rows) (x : Tickets)
    (a : Fin n) (c : Pos) (h : ∀ i, c = j → a ≠ e i ∧ a ≠ f i) :
    install j e f Z A T x a c = A a c := by
  simp only [install,Matrix.add_apply]
  rw [column_other j e _ _ _ _ (fun i ↦ or_iff_not_imp_right.mpr
    (fun hz ↦ (h i (not_not.mp hz)).1)),
    column_other j f _ _ _ _ (fun i ↦ or_iff_not_imp_right.mpr
    (fun hz ↦ (h i (not_not.mp hz)).2)),add_zero,add_zero]

def keep (j : Pos) (f : Sel) (A : Mask) : Rows := fun i ↦ A (f i) j

def change (j : Pos) (e f : Sel) (Z : Mask) (x : Tickets)
    (a : (Mask) × (Rows)) : (Mask) × (Rows) :=
  (install j e f Z a.1 a.2 x,keep j f a.1)

theorem inject (j : Pos) (e f : Sel) (h : Apart e f) (Z : Mask) (x : Tickets) :
    Function.Injective (change j e f Z x) := by
  rintro ⟨A,T⟩ ⟨B,U⟩ he
  obtain ⟨hm,hk⟩ := Prod.mk.inj he
  have read (i : Fin u) : A (e i) j = B (e i) j ∧ T i = U i := by
    have ha := congrArg (fun M ↦ M (e i) j) hm
    have hb := congrArg (fun M ↦ M (f i) j) hm
    simp only [at_first j e f h,at_second j e f h,sub_left_inj,add_left_inj] at ha hb
    cases hx : x i <;> simp [hx] at ha hb <;> simp_all only [add_right_inj,and_self]
  have ht : T = U := funext fun i ↦ (read i).2
  subst U
  have hf : fill j e f Z A T x = fill j e f Z B T x := by
    funext i
    have hi : A (f i) j = B (f i) j := congrFun hk i
    simp only [fill,hi,(read i).1]
  simp only [install,hf,add_left_inj] at hm
  rw [hm]

theorem mean_prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X × Y → ℝ) : (𝔼 u, F u) = 𝔼 x, 𝔼 y, F (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← Finset.sum_div]
  field_simp

variable [NeZero q]

theorem install_mean (j : Pos) (e f : Sel) (h : Apart e f) (Z : Mask) (x : Tickets)
    (F : (Mask) → ℝ) :
    (𝔼 A, 𝔼 T, F (install j e f Z A T x)) = 𝔼 A, F A := by
  let p := Equiv.ofBijective (change j e f Z x)
    ⟨inject j e f h Z x,Finite.injective_iff_surjective.mp (inject j e f h Z x)⟩
  have he := Fintype.expect_equiv p (fun a ↦ F (install j e f Z a.1 a.2 x))
    (fun a ↦ F a.1) (fun a ↦ rfl)
  rw [mean_prod,mean_prod] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.WordSwap
