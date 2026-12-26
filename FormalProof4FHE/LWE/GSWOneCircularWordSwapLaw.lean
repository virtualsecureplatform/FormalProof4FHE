import FormalProof4FHE.LWE.GSWOneCircularWordSwapDigits

/-! # A fresh column with only the pair orders varied -/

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

/-! ## Testing ordered pairs with fixed unordered values -/

section

variable {n m u q r b k w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "Tickets" => Bits u

/-- Fix all responses and all masks outside the selected pairs at
one column. Each bit chooses the order in one pair. -/
def Swaps (j : Pos) (e f : Sel) (X : Tickets → Raw) :=
  (∀ x y, (X x).2 = (X y).2) ∧
  (∀ a c, (∀ i, c = j → a ≠ e i ∧ a ≠ f i) →
    ∀ x y, (X x).1 a c = (X y).1 a c) ∧
  ∀ i, ∃ v w : Q, ∀ x,
    (X x).1 (e i) j = (if x i then w else v) ∧
    (X x).1 (f i) j = (if x i then v else w)

def Local (r b : ℕ) (j : Pos) (e f : Sel) (F : Test) :=
  ∀ X, Swaps j e f X → Dual r (2^b) (fun x ↦ accept F (X x))

def trial (s : K) (j : Pos) (e f : Sel) (Z : Raw) (A : Mask) (v : Body)
    (T : Rows) (z : Q) (x : Tickets) : Raw :=
  ((install j e f Z.1 A T x, binaryEmbed s ᵥ* A + v) + bump j z) + Z

noncomputable def table (s : K) (j : Pos) (e f : Sel) (F : Test) (Z : Raw) (A : Mask)
    (v : Body) (T : Rows) (z : Q) (x : Tickets) := accept F (trial s j e f Z A v T z x)

theorem slice (s : K) (j : Pos) (e f : Sel) (h : Apart e f) (Z : Raw)
    (A : Mask) (v : Body) (T : Rows) (z : Q) :
    Swaps j e f (trial s j e f Z A v T z) := by
  refine ⟨fun _ _ ↦ rfl,?_,?_⟩
  · intro a c ha x y
    simp only [trial,bump,Prod.mk_add_mk,Prod.fst_add,add_zero,
      Matrix.add_apply,stationary _ _ _ _ _ _ _ a c ha]
  intro i
  refine ⟨A (e i) j + Z.1 (e i) j,A (e i) j + T i + Z.1 (e i) j,fun x ↦ ?_⟩
  cases hx : x i <;>
    simp [trial,bump,at_first j e f h,at_second j e f h,hx]

theorem inactive (s : K) (f : Sel) (hf : ∀ i, s (f i) = false)
    (j : Pos) (T : Rows) (x : Tickets) :
    binaryEmbed s ᵥ* column f j T x = 0 := by
  funext c
  by_cases h : c = j
  · subst c
    have hh : binaryEmbed s ⬝ᵥ vector f T x = 0 := by
      simp [vector,dotProduct_sum,dotProduct_single,binaryEmbed,hf]
    simpa [vecMul,column] using hh
  simp [vecMul,column,Ne.symm h]

theorem trial_eq (s : K) (j : Pos) (e f : Sel) (he : ∀ i, s (e i) = true)
    (hf : ∀ i, s (f i) = false) (Z : Raw) (A : Mask) (v : Body) (T : Rows) (z : Q)
    (x : Tickets) :
    trial s j e f Z A v T (binarySubsetSum T x + z) x =
      ((install j e f Z.1 A T x,binaryEmbed s ᵥ* install j e f Z.1 A T x + v) + bump j z) + Z := by
  simp only [trial,bump,Prod.mk_add_mk,add_zero,install,vecMul_add,NativeWord.image s e he,
    inactive s f hf,Pi.single_add]
  rw [add_right_comm _ _ v]
  simp only [add_assoc]

end

/-! ## Recovering the full mask law at fixed swap choices -/

section

variable {n m u q r b k w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "Tickets" => Bits u
local notation "Fee" => (1/2:ℝ)^k
local notation "RoomFor" => NativeCube.Room u (r+1) w b k

variable [NeZero q]

theorem matched (s : K) (j : Pos) (e f : Sel) (h : Apart e f) (he : ∀ i, s (e i) = true)
    (hf : ∀ i, s (f i) = false) (F : Test) (Z : Raw) (v : Body) (x : Tickets) (z : Q) :
    (𝔼 A, 𝔼 T, NativeWord.table s e j (NativePublic.shift Z F) A v T (binarySubsetSum T x + z) x) =
      𝔼 A, 𝔼 T, table s j e f F Z A v T (binarySubsetSum T x + z) x := by
  let J := fun A ↦ accept F (((A, binaryEmbed s ᵥ* A + v) + bump j z) + Z)
  simp only [NativeWord.table_eq s e he,table,trial_eq s j e f he hf]
  change (𝔼 A, 𝔼 T, J (A + column e j T x)) = 𝔼 A, 𝔼 T, J (install j e f Z.1 A T x)
  rw [install_mean j e f h,Finset.expect_comm]
  apply NativeWord.same_mean
  intro T
  apply Fintype.expect_equiv (Equiv.addRight (column e j T x))
  intro A
  rfl

theorem joint (s : K) (j : Pos) (e f : Sel) (h : Apart e f) (he : ∀ i, s (e i) = true)
    (hf : ∀ i, s (f i) = false) (F : Test) (Z : Raw) (v : Body) (D : Q → Q) :
    (𝔼 A, 𝔼 x, correlated D (NativeWord.table s e j (NativePublic.shift Z F) A v) x) =
      𝔼 A, 𝔼 x, correlated D (table s j e f F Z A v) x := by
  rw [Finset.expect_comm,Finset.expect_comm (Finset.univ : Finset (Mask))]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp only [correlated,Finset.expect_comm (Finset.univ : Finset (Rows))
    (Finset.univ : Finset Q)]
  rw [Finset.expect_comm,Finset.expect_comm (Finset.univ : Finset (Mask))]
  exact Finset.expect_congr rfl fun z _ ↦ matched s j e f h he hf F Z v x (D z)

theorem separate (J : (Rows) → Q → Tickets → ℝ) (x : Tickets) :
    independentMean J x = correlated id J x := by
  apply Finset.expect_congr rfl
  intro T _
  symm
  apply Fintype.expect_equiv (Equiv.addLeft (binarySubsetSum T x))
  intro z
  rfl

theorem at_column {a : ℕ} (hq : q = 2^w * 2^(a+1)) (hd : r ≤ a) (hr : RoomFor)
    (s : K) (j : Pos) (e f : Sel)
    (h : Apart e f) (F : Test) (hl : Local r b j e f F) (Z : Raw) (A : Mask) (v : Body) :
    (𝔼 x, |correlated (bottom (a+1)) (table s j e f F Z A v) x -
      independentMean (table s j e f F Z A v) x|) ≤ Fee := by
  exact power hq (Nat.succ_le_succ hd) hr _ (fun T z ↦ hl _ (slice s j e f h Z A v T z))

theorem accurate {a : ℕ} (hq : q = 2^w * 2^(a+1)) (hd : r ≤ a) (hr : RoomFor) (χ : ProbComp Q)
    (s : K) (j : Pos) (e f : Sel) (he : ∀ i, s (e i) = true)
    (hf : ∀ i, s (f i) = false) (F : Test) (hl : Local r b j e f F) :
    Accurate χ a Fee s j e F := by
  have h : Apart e f := by
    intro i l hi
    have hh := he i
    rw [hi,hf] at hh
    contradiction
  intro Z
  unfold NativeWord.perturbed NativeWord.base
  rw [← exchange,← exchange]
  refine iid_average _ _ _ fun v _ ↦ ?_
  simp only [separate,joint s j e f h he hf F Z v]
  simp only [← separate]
  refine uniform_average _ _ fun A ↦ ?_
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (at_column hq hd hr s j e f h F hl Z A v)

end

end FormalProof4FHE.LWE.GSWOneCircular.WordSwap
