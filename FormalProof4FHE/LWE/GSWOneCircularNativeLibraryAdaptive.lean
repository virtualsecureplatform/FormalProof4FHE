import FormalProof4FHE.LWE.GSWOneCircularNativeLibraryChoose

/-! # Adaptive mask reads with a bound on heavily read pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy minimum loss negligible_loss)
open NativeInterior (Avoids)
open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)

/-! ## Accounting for the added rows -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price)

local notation "Fn" => StoredParity.Circuit.View k → Bool

variable {I L : Type}
local notation "Table" => Entries (dimension k)

open NativeAdaptive (mass Follows Efficient Padded Profiled missed)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "Book" => Fin (Nat.choose (dimension k) 2 + 1) → Finset (Fin (dimension k))
local notation "limit" => minimum k - dimension (atRoot k)

theorem mass_mono {X : Type} [Fintype X] (P : ProbComp X) (f b : X → Bool)
    (h : ∀ x, f x = true → b x = true) : mass P f ≤ mass P b := by
  simp only [NativeAdaptive.mass, Fixed.expand]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  cases he : f x with
  | true => rw [h x he]
  | false => cases b x <;> simp [Sketch.accept]

theorem follows_pad (f : Fn) (a : view → L) (V : L → Table) (A : L → Cells)
    (hf : Follows k f a V) : Follows k f a (fun l ↦ pad (A l) (V l)) := by
  intro X Y hv
  apply hf X Y
  exact ⟨hv.1, fun i j h ↦ hv.2 i j fun u z hz ↦ Finset.mem_union_left _ (h u z hz)⟩

theorem padded (A : Cells) (V : Table) : Padded k A (pad A V) := by
  intro u
  rw [rows_pad]
  exact Finset.subset_union_right

theorem avoids_pad (A : Cells) (V : Table) (ha : A.card = D)
    (hg : Free A (heavy V (limit))) : Avoids k A (pad A V) := by
  intro u hu
  apply hg u
  simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, rows_pad] at hu ⊢
  have hb := Finset.card_union_le (rows V u) A
  omega

noncomputable def excess (a : view → L) (V : L → Table) (x : view) :=
  decide (¬ Sparse D (heavy (V (a x)) (limit)))

theorem missed_le (a : view → L) (V : L → Table) (B : Book)
    (hb : ∀ i, (B i).card = D) (hg : ∀ G, Sparse D G → ∃ i, Free (B i) G) :
    let e := fun l ↦ first B (heavy (V l) (limit))
    mass idealView (missed k a B (fun l ↦ pad (B (e l)) (V l)) e) ≤
      mass idealView (excess k a V) := by
  intro e
  apply mass_mono
  intro x hx
  simp only [NativeAdaptive.missed, excess, decide_eq_true_eq] at hx ⊢
  intro hs
  exact hx (avoids_pad k _ _ (hb _) (first_free B _ (hg _ hs)))

end

/-! ## Security from the typical number of heavily read pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price)

local notation "Fn" => StoredParity.Circuit.View k → Bool

variable {I L : Type}
local notation "Table" => Entries (dimension k)

open NativeAdaptive (mass Follows Efficient Padded Profiled missed)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "m" => Nat.choose (dimension k) 2
local notation "Index" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "Book" => Fin (Nat.choose (dimension k) 2 + 1) → Finset (Fin (dimension k))
local notation "limit" => minimum k - dimension (atRoot k)

noncomputable def gateBound (J : Polynomial ℕ) :=
  let n := size
  let c := n * (n * (J + 0 + 1) + n * (4*n + 2)) + n
  let h := n^2 * (c + 0 + 1 + 1) + 0 + 1
  let e := h + (n^2 + 1) * (h + 0 + 1 + 1) + 1
  e + (J + (n^2 + 1)*(e + 0 + 1 + 1) + 1)

theorem gate_bound (J : Polynomial ℕ) :
    firstCost N m (J.eval k) + padCost m (J.eval k) (firstCost N m (J.eval k)) ≤
      (gateBound J).eval k := by
  have h : m ≤ N^2 := Nat.choose_le_pow _ _
  simp only [gateBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_ofNat, size_eq]
  change _ ≤ firstCost N (N^2) (J.eval k) +
    padCost (N^2) (J.eval k) (firstCost N (N^2) (J.eval k))
  unfold firstCost padCost
  gcongr

theorem efficient (a : view → L) (V : L → Table) (B : Book) (J : Polynomial ℕ)
    (hv : ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ V (a x))} (J.eval k)) :
    let e := fun l ↦ first B (heavy (V l) (limit))
    Efficient k a (fun l ↦ pad (B (e l)) (V l)) e ((gateBound J).eval k) := by
  intro e
  have he : ∀ i, Builds S {fun x ↦ decide (e (a x) = i)} (firstCost N m (J.eval k)) :=
    first_gate («m» := m) (n := N) B (fun x ↦ V (a x)) hv (limit)
  have h := gate_bound k J
  constructor
  · intro i
    convert (he i).budget ((Nat.le_add_right _ _).trans h) using 1
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  intro u j
  have hpad := pad_gate («m» := m) (n := N) B (fun x ↦ V (a x)) (fun x ↦ e (a x)) hv he u j
  exact hpad.budget ((Nat.le_add_left _ _).trans h)

/-- The only circuits required beyond the observer are the individual read
indicators. The pair count is tested under an independent ideal input. -/
def Limited (f : Fn) (r : ℕ) (η : ℝ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (a : view → L) (V : L → Table),
    Follows k f a V ∧ (∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ V (a x))} r) ∧
    mass idealView (excess k a V) ≤ η

theorem profiled (hk : D ≤ N) (f : Fn) (J : Polynomial ℕ) (η : ℝ)
    (h : Limited k f (J.eval k) η) :
    Profiled k f (N^2 + 1) ((gateBound J).eval k) η := by
  obtain ⟨L, hL, a, V, hf, hv, hx⟩ := h
  obtain ⟨B, hb, hg⟩ := library (dimension_ge _) hk
  let e := fun l ↦ first B (heavy (V l) (limit))
  refine ⟨Index, L, inferInstance, hL, ?_, a, B, fun l ↦ pad (B (e l)) (V l), e,
    fun i ↦ (hb i).ge, follows_pad k f a V _ hf, fun _ ↦ padded k _ _,
    efficient k a V B J hv, (missed_le k a V B hb hg).trans hx⟩
  rw [Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.choose_le_pow _ _) _

theorem secure (hl : Hard dimension) (P J : Polynomial ℕ)
    (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (f : ∀ i, StoredParity.Circuit.View i → Bool) (hf : Fixed.Circuit.Gates f P)
    (h : ∀ᶠ i in atTop, Limited i (f i) (J.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (Fixed.Circuit.observe f i))) := by
  apply NativeAdaptive.adaptive hl P (gateBound J) (size^2 + 1) η hη f hf
  filter_upwards [h, NativePatch.fits] with i hi hs
  rw [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,size_eq]
  apply profiled i _ _ J _ hi
  unfold NativePatch.size at hs
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
