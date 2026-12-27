import FormalProof4FHE.LWE.GSWOneCircularWindowMaskResponse

/-! # A uniform bound on response averages from mask summaries -/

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

/-! ## Testing one mask window given all the remaining bits and the responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k

local notation "W" => width k

local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Replies" => Bits (dimension k) → StoredParity.Circuit.Correction.Affine.Body k

variable {g : ℕ}
local notation "Xs" => Words (dimension k) g
local notation "Word" d:arg => Words (dimension k) d

/-- The summary may depend on the rest of the mask. The same code
must work for every setting of the responses. -/
def Summarizes (F : Fun) (c : Cols) (l g h : ℕ) (A : Mask) : Prop :=
  ∃ I : Type, ∃ _ : Fintype I, Fits N g h (Fintype.card I) ∧
    ∃ code : Word g → I, ∀ x x', code x = code x' → ∀ y : Y,
      F (write k c l A x,y) = F (write k c l A x',y)

noncomputable def point (F : Fun) (c : Cols) (l g : ℕ) (A : Mask) (v : Replies) :=
  𝔼 s, |𝔼 x : Word g, row k F c (l+g) (write k c l A x) s (v s)|

theorem point_bound {F : Fun} (hu : ∀ X, |F X| ≤ 1) {c : Cols} {l h : ℕ} {A : Mask}
    (hc : Summarizes k F c l g h A) (v : Replies) :
    point k F c l g A v ≤ (1/2:ℝ)^h := by
  obtain ⟨I,inst,hb,code,he⟩ := hc
  let G (s : Ks) (i : I) (b : Q) := F (write k c l A (Function.invFun code i),
    response k c g l A s (v s) + Pi.single c b)
  have hf (s : Ks) (x : Xs) (b : Q) :
      F (write k c l A x,response k c g l A s (v s) + Pi.single c b) = G s (code x) b :=
    he _ _ (Function.invFun_eq (f := code) ⟨x,rfl⟩).symm _
  refine le_trans (le_of_eq ?_) (CarryWindow.compressed code hb
    (f := fun s i ↦ lift k g l (G s i)) (fun s i ↦ anti k g l (G s i))
    (fun s i ↦ unit k g l (fun _ ↦ hu _)))
  unfold point CarryWindow.corr
  refine Finset.expect_congr rfl fun s _ ↦ congrArg abs ?_
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [row_eq]
  exact congrArg (fun f ↦ lift k g l f (value x s)) (funext (hf s x))

theorem coarse {F : Fun} (hu : ∀ X, |F X| ≤ 1) (c : Cols) (l g : ℕ) (A : Mask) (v : Replies) :
    point k F c l g A v ≤ 1 := by
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  rw [row_eq]
  exact unit k g l (fun _ ↦ hu _) _

theorem selected (F : Fun) (c : Cols) (l : ℕ) (hl : l+g < W) (v : Replies) :
    (𝔼 s, |coefficient k F s c (l+g) (v s)|) ≤ 𝔼 A, point k F c l g A v := by
  unfold point
  rw [Finset.expect_comm (s := (Finset.univ : Finset Mask))]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [coefficient_eq,resample k c l hl]
  exact Finset.abs_expect_le _ _

end

/-! ## From a summary with exceptions to a bound uniform over phases -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Replies" => Bits (dimension k) → StoredParity.Circuit.Correction.Affine.Body k

variable {g : ℕ}
local notation "Word" d:arg => Words (dimension k) d

def SmallMean (F : Fun) (c : Cols) (j h : ℕ) : Prop :=
  ∀ v : Replies, (𝔼 s, |coefficient k F s c j (v s)|) ≤ (1/2:ℝ)^h

def Bounded (T : set) (F : Fun) (h : ℕ) :=
  ∀ c t, Affected k T c t → SmallMean k F c t.val h

def Encoded (F : Fun) (c : Cols) (l g h : ℕ) : Prop :=
  ∃ b, b + CarryWindow.saving N g h ≤ (g+1)*N ∧ ∃ code : Word g → Bits b,
    ∀ A B : Mask, SameOutside k c l (l+g) A B →
      code (window k c g l A) = code (window k c g l B) → ∀ y : Y, F (A,y) = F (B,y)

theorem summarizes {F : Fun} {c : Cols} {l h : ℕ} (hl : l+g < W)
    (he : Encoded k F c l g h) (A : Mask) :
    Summarizes k F c l g h A := by
  obtain ⟨b,hb,code,hi⟩ := he
  refine ⟨Bits b,inferInstance,by simpa using CarryWindow.bits_fit hb,code,?_⟩
  intro x x' hx y
  refine hi _ _ (fun i d t ht ↦ (fixed k c l A x hl i d t ht).trans
    (fixed k c l A x' hl i d t ht).symm) ?_ y
  rw [read k c l A x hl,read k c l A x' hl]
  exact hx

theorem exact_mean {F : Fun} (hu : ∀ X, |F X| ≤ 1) {c : Cols} {l h : ℕ}
    (hl : l+g < W) (he : Encoded k F c l g h) :
    SmallMean k F c (l+g) h := fun v ↦
  (selected k F c l hl v).trans (Finset.expect_le Finset.univ_nonempty
    (fun A _ ↦ point_bound k hu (summarizes k hl he A) v))

noncomputable def failure (F : Fun) (c : Cols) (l g h : ℕ) : ℝ :=
  𝔼 A, if Summarizes k F c l g h A then 0 else 1

theorem usual_mean {F : Fun} (hu : ∀ X, |F X| ≤ 1) {c : Cols} {l h : ℕ}
    (hl : l+g < W) (he : failure k F c l g (h+1) ≤ (1/2:ℝ)^(h+1)) :
    SmallMean k F c (l+g) h := by
  intro v
  refine (selected k F c l hl v).trans ?_
  have hb : failure k F c l g (h+1) + (1/2:ℝ)^(h+1) ≤ (1/2:ℝ)^h := by
    rw [pow_succ] at he ⊢
    linarith
  refine le_trans ?_ hb
  unfold failure
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty ((1/2:ℝ)^(h+1)),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  split
  next ha => rw [zero_add]; exact point_bound k hu ha v
  exact (coarse k hu c l g A v).trans (le_add_of_nonneg_right (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowMask
