import FormalProof4FHE.LWE.GSWOneCircularRowChoicesSecurity

/-! # Returning one bit to the holder of a mask row -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowView
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)

/-! ## Separating one mask row from the other rows -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)

local notation "high" => NativeHints.upperPart k Finset.univ

def VariableColumn (c : Col) := ∃ i j b, Active k c i j b

/-- All responses and the masks outside the high off-diagonal columns
are public inputs to the two parties. -/
def Common (X Z : Obs) :=
  Z.2 = X.2 ∧ ∀ u, ¬ VariableColumn k u → ∀ i, Z.1 i u = X.1 i u

def without (p : I) (A : Mask) : Mask := Matrix.of fun i u ↦ if i = p then 0 else A i u

def Fits (D : offer) (p : I) (R : (Y → Mask → ℝ) → Prop) :=
  ∀ X, ∃ F, R F ∧ ∀ Z, Common k X Z → test k D Z = F (Z.1 p) (without k p Z.1)

variable (σ : Equiv.Perm (Fin (count k))) (p : Fin (dimension k)) (c : Fin (count k))
  (l : ℕ) (X : HelperEntropy.Observation k)

theorem fixed (hc : VariableColumn k c) (s x : Ks) :
    Common k X (shifted k σ p c l X s x) := by
  refine ⟨Pivotal.responses k σ p c l X s x, ?_⟩
  intro u hu i
  exact Pivotal.unchanged k σ p c l X s x i u (fun h ↦ hu (h.symm ▸ hc))
    ((Pivotal.support k u).resolve_right hu)

def first (s : Ks) (a : Bool) : Y :=
  (shifted k σ p c l X s (fun _ ↦ a)).1 p

def rest (x : Ks) : Mask :=
  without k p (shifted k σ p c l X (fun _ ↦ false) x).1

theorem first_eq (s x : Ks) :
    (shifted k σ p c l X s x).1 p = first k σ p c l X s (x p) := by
  funext u
  unfold first
  by_cases hu : u = c
  · subst u
    rw [Pivotal.at_column,Pivotal.at_column]
    rfl
  rw [Pivotal.at_row k σ p c l X s x u hu,Pivotal.at_row k σ p c l X s _ u hu]

theorem rest_eq (s x : Ks) :
    without k p (shifted k σ p c l X s x).1 = rest k σ p c l X x := by
  ext i u
  simp only [rest,without,Matrix.of_apply]
  split
  · rfl
  rename_i hi
  by_cases hu : u = c
  · subst u
    rw [Pivotal.at_column,Pivotal.at_column]
  rw [Pivotal.elsewhere k σ p c l X s x i u hi hu,
    Pivotal.elsewhere k σ p c l X _ x i u hi hu]

theorem split_view {D : offer} {R : (Y → Mask → ℝ) → Prop} (hc : VariableColumn k c)
    (h : Fits k D p R) :
    ∃ F, R F ∧ Pivotal.table k D σ p c l X =
      fun s x ↦ F (first k σ p c l X s (x p)) (rest k σ p c l X x) := by
  obtain ⟨F,hF,he⟩ := h X
  refine ⟨F,hF,?_⟩
  funext s x
  rw [Pivotal.table,he _ (fixed k σ p c l X hc s x),first_eq,rest_eq]

end

/-! ## Returning one bit to the holder of a mask row -/

section

variable {U V S X : Type} {b : ℕ} {F : U → V → ℝ}

theorem send (h : Tree 1 b F) (u : S → Bool → U) (v : X → V) (t : X → Bool) :
    Tree 1 (b+1) (fun s x ↦ F (u s (t x)) (v x)) := by
  convert NativeSparse.Tree.right t (h.pull (fun s ↦ u s true) v) (h.pull (fun s ↦ u s false) v) using 1
  funext s x
  cases t x <;> simp

theorem send_random (h : Random 1 b F) (u : S → Bool → U) (v : X → V) (t : X → Bool) :
    Random 1 (b+1) (fun s x ↦ F (u s (t x)) (v x)) := by
  obtain ⟨J,hJ,μ,B,hp,hs,hb,he⟩ := h
  exact ⟨J,hJ,μ,fun i s x ↦ B i (u s (t x)) (v x),hp,hs,
    fun i ↦ send (hb i) u v t,fun _ _ ↦ he _ _⟩

variable [Fintype V] [Fintype X]

theorem send_rank (h : (Matrix.of F).rank ≤ 2^b) (u : S → Bool → U)
    (v : X → V) (t : X → Bool) :
    (Matrix.of (fun s x ↦ F (u s (t x)) (v x))).rank ≤ 2^(b+1) := by
  let A (a : Bool) := (Matrix.of F).submatrix (fun s ↦ u s a) v
  let B (a : Bool) := Matrix.diagonal (fun x ↦ if t x = a then (1:ℝ) else 0)
  have he : Matrix.of (fun s x ↦ F (u s (t x)) (v x)) =
      A true * B true + A false * B false := by
    ext s x
    cases hx : t x <;> simp [A,B,Matrix.mul_diagonal,hx]
  have ha (a : Bool) : (A a * B a).rank ≤ 2^b :=
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_submatrix_le _ _ _)).trans h
  rw [he,pow_succ,mul_two]
  exact (PairRank.add_rank _ _).trans (Nat.add_le_add (ha _) (ha _))

theorem encode_rank {L : Type} [Fintype L] (e : U → L) (g : L → V → ℝ) :
    (Matrix.of (fun u v ↦ g (e u) v)).rank ≤ Fintype.card L :=
  ((Matrix.of g).rank_submatrix_le e id).trans (Matrix.rank_le_card_height _)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowView
