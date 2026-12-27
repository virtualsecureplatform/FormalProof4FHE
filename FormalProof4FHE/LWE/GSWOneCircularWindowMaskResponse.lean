import FormalProof4FHE.LWE.GSWOneCircularWindowMaskResampling

/-! # Contribution of a window to the response under the same secret -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.WindowMask

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open GSWMixedStoredView
open StoredParity.Circuit (Circular)
open PrecisionGates (twoWidths twoWidths_fits)
open PairBalance (test)
open IntervalBits (bitAt frame mass)
open DigitSlice (maskAt coefficient avg layer line)
open CarryWindow (Digit Words value half Anti Fits)
open HiddenEntries (Affected)

/-! ## Factoring the response through the window modulus -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)

local notation "z" => (2 : ZMod (modulus k))

variable {g : ℕ}

noncomputable def lift (g l : ℕ) (G : Q → ℝ) (r : Digit g) :=
  layer k (l+g) G (z^l * (r.val:Q))

theorem natural (g l : ℕ) (G : Q → ℝ) (r : ℕ) :
    lift k g l G (r:Digit g) = layer k (l+g) G (z^l * (r:Q)) := by
  unfold lift
  rw [ZMod.val_natCast]
  have h : z^l * (r:Q) =
      z^l * ((r%2^(g+1):ℕ):Q) + z^(l+g+1)*((r/2^(g+1):ℕ):Q) := by
    rw [show l+g+1 = l+(g+1) by omega,pow_add z l (g+1),mul_assoc,← mul_add]
    congr 1
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun m : ℕ ↦ (m:Q)) (Nat.mod_add_div r (2^(g+1))).symm
  rw [h,DigitSlice.discard]

theorem anti (g l : ℕ) (G : Q → ℝ) : Anti (lift k g l G) := by
  intro r
  have h : r + half g = ((r.val + 2^g:ℕ):Digit g) := by
    simp [half]
  rw [h,natural,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,mul_add,← pow_add,DigitSlice.anti]
  rfl

theorem unit (g l : ℕ) {G : Q → ℝ} (hu : ∀ b, |G b| ≤ 1) (r : Digit g) :
    |lift k g l G r| ≤ 1 := by
  have ha (b : Q) : |avg k (l+g+1) G b| ≤ 1 :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hu _)
  let a := z^l * (r.val:Q)
  unfold lift layer
  have h := DigitSlice.two_parts k (l+g) G a
  have h₁ := abs_le.mp (ha a)
  have h₂ := abs_le.mp (ha (a + z^(l+g)))
  unfold a at h h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith

end

/-! ## The contribution of one resampled column to the response -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k

local notation "z" => (2 : ZMod (modulus k))

local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

variable {g : ℕ}
local notation "Dg" => Digit g
local notation "Xs" => Words (dimension k) g

def total (s : Ks) (x : Xs) : ℕ := ∑ i, if s i then (x i).val else 0

theorem residue (s : Ks) (x : Xs) : (total k s x:Dg) = value x s := by
  simp [total,CarryWindow.value,CarryWindow.rest]

theorem dot (l : ℕ) (s : Ks) (x : Xs) :
    (binaryEmbed s ⬝ᵥ offset k l x) = z^l * (total k s x:Q) := by
  rw [total,Nat.cast_sum,Finset.mul_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> simp [binaryEmbed,offset,hs]

theorem column (c : Cols) (s : Ks) (a : V) :
    binaryEmbed s ᵥ* maskAt k c a = Pi.single c (binaryEmbed s ⬝ᵥ a) := by
  ext d
  by_cases hd : d = c
  · subst d
    simp only [vecMul,maskAt,Pi.single_eq_same]
  simp [vecMul,maskAt,Pi.single_eq_of_ne hd,dotProduct]

def response (c : Cols) (g l : ℕ) (A : Mask) (s : Ks) (v : Y) :=
  binaryEmbed s ᵥ* clear k c g l A + v

theorem signal (c : Cols) (l : ℕ) (A : Mask) (s : Ks) (v : Y) (x : Xs) (b : Q) :
    binaryEmbed s ᵥ* write k c l A x + v + Pi.single c b =
      response k c g l A s v + Pi.single c (z^l * (total k s x:Q) + b) := by
  rw [write,vecMul_add,column,dot,Pi.single_add,response]
  abel

noncomputable def row (F : Fun) (c : Cols) (j : ℕ) (A : Mask) (s : Ks) (v : Y) :=
  layer k j (fun b ↦ F (A,binaryEmbed s ᵥ* A + v + Pi.single c b)) 0

theorem row_eq (F : Fun) (c : Cols) (l : ℕ) (A : Mask) (s : Ks) (v : Y) (x : Xs) :
    row k F c (l+g) (write k c l A x) s v =
      lift k g l (fun b ↦ F (write k c l A x,response k c g l A s v + Pi.single c b))
        (value x s) := by
  rw [← residue,natural]
  simp only [row,layer,avg,zero_add,signal]

theorem coefficient_eq (F : Fun) (c : Cols) (j : ℕ) (s : Ks) (v : Y) :
    coefficient k F s c j v = 𝔼 A, row k F c j A s v := by
  rw [coefficient,DigitSlice.identity]
  simp only [row,layer,line,avg,mass,frame,Finset.expect_sub_distrib,add_assoc]
  exact congrArg₂ (· - ·) (Finset.expect_comm _ _ _) (Finset.expect_comm _ _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowMask
