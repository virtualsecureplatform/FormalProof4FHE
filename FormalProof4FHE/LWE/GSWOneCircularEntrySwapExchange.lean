import FormalProof4FHE.LWE.GSWOneCircularEntrySwapDigits

/-! # Two chosen words or just their two highest bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open NativeBias (uniform_average)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run rowMask)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeHints (observeBody)
open NativeMirror (MapPos MapCol top single shift_save)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeXor (Fits)
open GSWBinaryRandomization (Monomial monomialValue)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "Col" => Fin (count k)

local notation "Pos" => Fin (dimension k)

local notation "Digit" => Fin (width k)
local notation "Shuffle" => Equiv.Perm (Fin (dimension k) × Fin (width k))
open IntervalBits (bitAt bit_add toggle)

def whole (i j : Pos) (c : Col) (X : Obs) : Obs :=
  (fun p a ↦ X.1 (if a = c then Equiv.swap i j p else p) a,X.2)

def byRow (i j : Pos) : Shuffle :=
  Equiv.prodCongr (Equiv.swap i j) (Equiv.refl _)

theorem word_eq (i j : Pos) (c : Col) :
    whole k i j c = permute k c (byRow k i j) := by
  funext X
  refine equal_on k c _ _ ?_ ?_ rfl
  · intro t
    rw [permute_at]
    simp [orders,whole,byRow]
  intro p a ha
  rw [permute_out k _ _ _ _ _ ha]
  simp [whole,ha]

theorem exchange_whole (i j : Pos) (c : Col) : Exchange k i j c (whole k i j c) := by
  rw [word_eq]
  exact permute_exchange k c _ _ _ (by simp [byRow])

/-- Exchange only the most significant bits. The mask words keep
all of their other digits in place. -/
noncomputable def upper (i j : Pos) (c : Col) :=
  permute k c (Equiv.swap (i,last k) (j,last k))

theorem exchange_upper (i j : Pos) (c : Col) : Exchange k i j c (upper k i j c) :=
  permute_exchange k c _ _ _ (Equiv.swap_apply_left _ _)

theorem bit_eq (i j : Pos) (c : Col) (X : Obs) (p : Pos) (a : Col) (b : Digit) :
    digits k ((upper k i j c X).1 p a) b =
      digits k (X.1 (if a = c ∧ b = last k then Equiv.swap i j p else p) a) b := by
  by_cases ha : a = c
  · subst a
    change orders k c (upper k i j c X) (p,b) = _
    rw [upper,permute_at]
    by_cases hb : b = last k
    · subst b
      by_cases hp : p = i
      · subst p
        simp [orders]
      by_cases ht : p = j
      · subst p
        simp [orders]
      simp [orders,Equiv.swap_apply_of_ne_of_ne hp ht,Equiv.swap_apply_of_ne_of_ne
        (show (p,last k) ≠ (i,last k) by simp [hp]) (show (p,last k) ≠ (j,last k) by simp [ht])]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hb]) (by simp [hb])]
    simp [orders,hb]
  rw [upper,permute_out k _ _ _ _ _ ha]
  simp [ha]

end

section

variable (c : MapCol) (i j : MapPos)

theorem pseudorandom_iff_whole (hij : ∀ k, i k ≠ j k) :
    Pseudorandom ↔ Secure (fun k ↦ whole k (i k) (j k) (c k)) :=
  pseudorandom_iff (c := c) hij (fun k ↦ exchange_whole k _ _ _)

theorem pseudorandom_iff_upper (hij : ∀ k, i k ≠ j k) :
    Pseudorandom ↔ Secure (fun k ↦ upper k (i k) (j k) (c k)) :=
  pseudorandom_iff (c := c) hij (fun k ↦ exchange_upper k _ _ _)

theorem circular_iff_whole (hl : Hard dimension) (hij : ∀ k, i k ≠ j k) :
    Circular ↔ Secure (fun k ↦ whole k (i k) (j k) (c k)) :=
  circular_iff hl (c := c) hij (fun k ↦ exchange_whole k _ _ _)

theorem circular_iff_upper (hl : Hard dimension) (hij : ∀ k, i k ≠ j k) :
    Circular ↔ Secure (fun k ↦ upper k (i k) (j k) (c k)) :=
  circular_iff hl (c := c) hij (fun k ↦ exchange_upper k _ _ _)

def left : MapPos := fun k ↦ ⟨0,by rw [dim_formula]; positivity⟩

def right : MapPos := fun k ↦ ⟨1,by
  rw [dim_formula]
  have : 0 < (k+1)^5 := by positivity
  omega⟩

theorem apart (k : ℕ) : left k ≠ right k := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

theorem first_words (hl : Hard dimension) :
    Circular ↔ Secure (fun k ↦ whole k (left k) (right k)
      (publicColumn (native k) (n := dimension k) (NativePublic.first k))) :=
  circular_iff_whole (fun k ↦ publicColumn (native k) (n := dimension k) (NativePublic.first k))
    left right hl apart

theorem first_bits (hl : Hard dimension) :
    Circular ↔ Secure (fun k ↦ upper k (left k) (right k)
      (publicColumn (native k) (n := dimension k) (NativePublic.first k))) :=
  circular_iff_upper (fun k ↦ publicColumn (native k) (n := dimension k) (NativePublic.first k))
    left right hl apart

end

end FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
