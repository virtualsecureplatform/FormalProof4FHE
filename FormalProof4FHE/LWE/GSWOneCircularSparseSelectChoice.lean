import FormalProof4FHE.LWE.GSWOneCircularSparseCoverGroups

/-! # Choosing the first usable block with polynomially many gates -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseSelect
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Reorder.Block.Fixed hiding size


open NativeLibrary (Free first first_free first_gate firstCost validCost)
open DigitSchedule (Cheap expand expanded)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open DigitSlice (Observers Secure)
open Finset

/-! ## Polynomial cost of finding a block with no flagged edge -/

section

variable (k : ℕ) {m d t : ℕ}
local notation "N" => dimension k
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Idx" => Fin (m+1)
local notation "Book" => Fin (m+1) → Finset (Fin (dimension k))
local notation "S" => StoredParity.Circuit.wires k

def allowance (a k : ℕ) := (a+1)*(Nat.log 2 (k+1) + 1)

noncomputable def pieces (a : ℕ) : Polynomial ℕ :=
  (size^2+1) * (4*(Polynomial.X+1)^2)^(a+1)

theorem pieces_bound (a : ℕ) :
    SparseCover.last N (allowance a k) + 1 ≤ (pieces a).eval k := by
  rw [SparseCover.length]
  simp only [pieces,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
  refine Nat.mul_le_mul (Nat.add_le_add_right (Nat.choose_le_pow _ _) _) ?_
  rw [allowance,mul_left_comm 2,mul_comm (a+1),pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [mul_comm 2,pow_mul,pow_succ 2 (Nat.log 2 (k+1)),mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2)

theorem allowance_pos (a : ℕ) : 0 < allowance a k := by unfold allowance; positivity

noncomputable def selector (U J : Polynomial ℕ) :=
  let n := size
  let c := n * (n * (J + 0 + 1) + n * (4*n + 2)) + n
  let h := n^2 * (c + 0 + 1 + 1) + 0 + 1
  h + U * (h + 0 + 1 + 1) + 1

theorem selector_bound (U J : Polynomial ℕ) (hm : m+1 ≤ U.eval k) :
    firstCost N m (J.eval k) ≤ (selector U J).eval k := by
  simp only [selector,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
  change _ ≤ validCost N (J.eval k) + U.eval k * (validCost N (J.eval k) + 0 + 1 + 1) + 1
  unfold firstCost
  gcongr

theorem first_size (U J : Polynomial ℕ) (hm : m+1 ≤ U.eval k) (B : Book) (H : Flags)
    (h : Cheap k H (J.eval k)) (i : Idx) :
    Builds S {fun x ↦ decide (first B (H x) = i)} ((selector U J).eval k) := by
  have he : ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ expand k (H x))} (J.eval k) := by
    intro u j
    simpa [DigitSchedule.expand] using h u
  have ht := first_gate B (fun x ↦ expand k (H x)) he 1 i
  simp only [expanded] at ht
  exact ht.budget (selector_bound k U J hm)

end

/-! ## Selecting the first usable block after an accepting run -/

section

variable (k : ℕ) {m d t : ℕ}
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Idx" => Fin (m+1)
local notation "Book" => Fin (m+1) → Finset (Fin (dimension k))
local notation "S" => StoredParity.Circuit.wires k

noncomputable def gates (U P J : Polynomial ℕ) := P + selector U J + 1

def selected (H : Flags) (f : Fn) (z : Graph → Bool) (x : view) := f x && z (H x)

noncomputable def keep (L : Book) (H : Flags) (f : Fn) (i : Idx) :=
  selected k H f (fun G ↦ decide (first L G = i))

theorem keep_size (U P J : Polynomial ℕ) (hm : m+1 ≤ U.eval k) (L : Book) (H : Flags)
    (h : Cheap k H (J.eval k)) (f : Fn) (hf : Builds S {f} (P.eval k)) (i : Idx) :
    Mixture S (tap (keep k L H f i)) ((gates U P J).eval k) := by
  apply NativeAdaptive.deterministic
  rw [gates,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact combine hf (first_size k U J hm L H h i) (· && ·)

theorem partition (L : Book) (H : Flags) (f : Fn) (x : view) :
    (∑ i, Sketch.accept (pure (keep k L H f i x))) = Sketch.accept (pure (f x)) := by
  rw [Finset.sum_eq_single (first L (H x))]
  · simp [keep,selected]
  · intro i _ hi
    simp [keep,selected,Ne.symm hi,Sketch.accept]
  · simp

/-- Every postselection using the flagged pairs is allowed. On acceptance
the chosen block must avoid those pairs. -/
def Restores (H : Flags) (f : Fn) (ε : ℝ) :=
  ∀ (A : Cells) (z : Graph → Bool),
    (∀ x, selected k H f z x = true → Free A (H x)) →
    NativeInterior.error k (fun _ ↦ A) (tap (selected k H f z)) ≤ ε

theorem Restores.keep_le {H : Flags} {f : Fn} {ε : ℝ} (h : Restores k H f ε)
    (L : Book) (hh : ∀ x, f x = true → ∃ i, Free (L i) (H x)) (i : Idx) :
    NativeInterior.error k (fun _ ↦ L i) (tap (keep k L H f i)) ≤ ε := by
  apply h
  intro x hx
  simp only [selected,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.2 ▸ first_free L _ (hh x hx.1)

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseSelect
