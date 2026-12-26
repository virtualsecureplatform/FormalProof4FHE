import FormalProof4FHE.LWE.GSWOneCircularNativeAdaptiveLeaves

/-! # Adaptive mask access on the fresh GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAdaptive
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open FormalProof4FHE.BlockBinary
open Mini.Remix (atRoot)
open NativeMeasure (law real_law)
open NativeHints (translated)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy uses minimum miss failure)
open Switch.Slice.Partial.Graph.Gates.Unread (loss failure_bound negligible_loss)
open NativeInterior (outside outside_fixed Avoids Available)
open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)

/-! ## Counting visible rows and testing support -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation (threshold select every)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (ones)

variable {X : Type} {S : Signals X} {n r : ℕ}

def counter (n r : ℕ) := n * (n*(r+0+1) + adder n) + n

theorem count_gate (V : X → Finset (Fin n))
    (hv : ∀ i, Builds S {fun x ↦ decide (i ∈ V x)} r) (t : ℕ) :
    Builds S {fun x ↦ decide (t ≤ (V x).card)} (counter n r) := by
  let q := 2^n
  let _ : NeZero q := ⟨by unfold q; positivity⟩
  have hh (i : Fin n) :
      Has S n (fun x ↦ if decide (i ∈ V x) then (1 : ZMod q) else 0) (n*(r+0+1)) :=
    select (a := 0) (b := r) (hv i) (constant 1)
  have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
    (show q = 2^n by rfl) _ hh Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hs
  have he (x : X) :
      (∑ i, if decide (i ∈ V x) then (1 : ZMod q) else 0).val = (V x).card := by
    have hl : (V x).card < q := (Finset.card_le_univ _).trans_lt (by
      rw [Fintype.card_fin]
      exact Nat.lt_two_pow_self)
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt hl]
  simpa only [he,counter] using threshold (show q = 2^n by rfl) hs t

theorem includes_gate (T : Finset (Fin n)) (V : X → Finset (Fin n))
    (hv : ∀ i, Builds S {fun x ↦ decide (i ∈ V x)} r) :
    Builds S {fun x ↦ decide (T ⊆ V x)} (n*(r+0+1+1)) := by
  have hh (i : Fin n) : Builds S {fun x ↦ decide (i ∈ T → i ∈ V x)} (r+0+1) := by
    convert combine (hv i) (.constant _ (decide (i ∈ T))) (fun z w ↦ (!w) || z) using 1
    congr 1
    funext x
    by_cases hi : i ∈ T <;> simp [hi]
  have h := every (fun i x ↦ i ∈ T → i ∈ V x) hh
  rw [Fintype.card_fin] at h
  convert h using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [Finset.subset_iff]

def pairTest (A : Finset (Fin n)) (V : X → Entries n) (s : Bits n) (t : ℕ)
    (u : Triangle.Index n) (x : X) :=
  if u ∈ heavy (V x) t then
    decide (¬ ((Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A))
  else !(decide (ones s ⊆ rows (V x) u))

def checkCost (n r : ℕ) := counter n r + n*(r+0+1+1) + 1

theorem pairTest_gate (A : Finset (Fin n)) (V : X → Entries n) (s : Bits n) (t : ℕ)
    (u : Triangle.Index n) (hv : ∀ j, Builds S {fun x ↦ decide ((u,j) ∈ V x)} r) :
    Builds S {pairTest A V s t u} (checkCost n r) := by
  let F := fun x ↦ rows (V x) u
  have hf (j : Fin n) : Builds S {fun x ↦ decide (j ∈ F x)} r := by
    simpa [F,rows] using hv j
  convert combine (count_gate F hf t) (includes_gate (ones s) F hf)
    (fun b h ↦ if b then decide (¬ ((Half.pair u).1 ∈ A ∧ (Half.pair u).2 ∈ A))
      else !h) using 1
  congr 1
  funext x
  simp [pairTest,heavy,F]
  rfl

end

/-! ## Circuits for the adaptive choice of a block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price Apart Consistent shortfall)

local notation "Fn" => StoredParity.Circuit.View k → Bool

variable {I L : Type}
local notation "Pairs" => Triangle.Index (dimension k)
local notation "Table" => Entries (dimension k)

open IntervalCover.Circuit.Gates.Validation (every)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem tests_iff (A : Cells) (V : view → Table) (s : Ks) (x : view) :
    (∀ u, pairTest A V s (minimum k) u x = true) ↔
      Avoids k A (V x) ∧ Available k (V x) s := by
  constructor
  · intro h
    constructor
    · intro u hu hi hj
      simpa [pairTest,hu,hi,hj] using h u
    intro u hu
    simpa [pairTest,hu] using h u
  rintro ⟨ha,hs⟩ u
  by_cases hu : u ∈ heavy (V x) (minimum k)
  · simp [pairTest,hu]
    exact or_iff_not_imp_left.mpr fun h ↦ ha u hu (not_not.mp h)
  simp [pairTest,hu,hs u hu]

noncomputable def price (B : Polynomial ℕ) :=
  let d := size
  let c := d * (d*(B+0+1) + d*(4*d+2)) + d
  B + d^2 * (c + d*(B+0+1+1) + 1 + 1) + 1

theorem price_eval (B : Polynomial ℕ) :
    (price B).eval k = B.eval k + N^2 * (checkCost N (B.eval k) + 1) + 1 := by
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
  rfl

def Efficient (a : view → L) (V : L → Table) (choose : L → I) (r : ℕ) :=
  (∀ i, Builds S {fun x ↦ decide (choose (a x) = i)} r) ∧
    ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ V (a x))} r

theorem part_size (a : view → L) (A : I → Cells) (V : L → Table) (choose : L → I)
    (B : Polynomial ℕ) (h : Efficient k a V choose (B.eval k)) (i : I) (s : Ks) :
    Builds S {part k a A V choose i s} ((price B).eval k) := by
  let C := fun (u : Pairs) (x : view) ↦ pairTest (A i) (V ∘ a) s (minimum k) u x = true
  have hc (u : Pairs) : Builds S {fun x ↦ decide (C u x)} (checkCost N (B.eval k)) := by
    convert pairTest_gate (A i) (V ∘ a) s (minimum k) u (h.2 u) using 1
    congr 1
  have ht := every C hc
  have hr : Fintype.card (Pairs) ≤ N^2 := by
    simp only [Triangle.Index,Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  rw [price_eval]
  have hm := ht.budget (Nat.mul_le_mul_right _ hr)
  convert combine (h.1 i) hm (· && ·) using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [part,permitted,decide_eq_true_eq,Bool.and_eq_true,C,tests_iff]
  rfl

/-- Only the choice of block and the read indicators have to be computed.
The set of possible transcripts may be much larger than the set of blocks. -/
def Profiled (f : Fn) (m r : ℕ) (η : ℝ) : Prop :=
  ∃ (I L : Type) (_ : Fintype I) (_ : Fintype L), Fintype.card I ≤ m ∧
    ∃ (a : view → L) (A : I → Cells) (V : L → Table) (choose : L → I),
      (∀ i, D ≤ (A i).card) ∧ Follows k f a V ∧
      (∀ l, Padded k (A (choose l)) (V l)) ∧ Efficient k a V choose r ∧
      mass idealView (missed k a A V choose) ≤ η

theorem of_profiled (f : Fn) (B : Polynomial ℕ) {m : ℕ} {η : ℝ}
    (h : Profiled k f m (B.eval k) η) : Certified k f m ((price B).eval k) (η + loss k) := by
  obtain ⟨I,L,hI,hL,hm,a,A,V,choose,ha,hf,hp,hg,he⟩ := h
  exact certify k a A V choose f hf hp hm ha (part_size k a A V choose B hg) he

theorem adaptive (hl : Hard dimension) (P J B : Polynomial ℕ)
    (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (f : ∀ i, StoredParity.Circuit.View i → Bool) (hf : Fixed.Circuit.Gates f P)
    (h : ∀ᶠ i in atTop, Profiled i (f i) (B.eval i) (J.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (Fixed.Circuit.observe f i))) := by
  apply secure hl P (price J) B _ (negligible_ofReal_add hη negligible_loss) f hf
  filter_upwards [h] with i hi
  exact of_profiled i _ J hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAdaptive
