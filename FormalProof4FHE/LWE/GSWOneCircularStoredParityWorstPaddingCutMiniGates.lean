import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniView

/-! # Wiring the smaller ordinary samples into the public rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini

variable {l m : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

theorem cut_bit (h : LayoutFit k l m) (x : R) (a : Fin w) :
    (word w (cut k h x)).getLsbD a.val = (word (width l) x).getLsbD a.val := by
  have ha := lt_of_lt_of_le a.isLt h.bits
  have he : cut k h x = (↑x.val : Z) :=
    (congrArg (cut k h) (ZMod.natCast_zmod_val x)).symm.trans (map_natCast _ _)
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,decide_eq_true ha,Bool.true_and]
  rw [he,ZMod.val_natCast,show D = 2^w by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true a.isLt,Bool.true_and]

local notation "freshWires" => batch (modulus l) (dimension l) m (width l)

theorem public_gates (h : LayoutFit k l m) (C : Tbl) :
    Builds freshWires (pull (publicView k h C) (batch D N r₀ w)) 0 := by
  have hc : Builds freshWires (freshWires ∪ Set.range (fun b : Bool ↦ fun _ : BatchTranscript R n m ↦ b)) 0 := by
    have ht := bank (fun b : Bool ↦ fun _ : BatchTranscript R n m ↦ b) (Builds.constant freshWires)
    rw [mul_zero] at ht
    exact (Builds.wires (Set.Subset.refl freshWires)).parallel ht
  refine hc.series (Builds.wires ?_)
  rintro _ ⟨_,⟨⟨i,j,a⟩,rfl⟩,rfl⟩
  let z : Fin (width l) := ⟨a.val,lt_of_lt_of_le a.isLt h.bits⟩
  cases i with
  | none =>
    left
    refine ⟨(none,Fin.castLE h.rows j,z),?_⟩
    funext X
    exact (cut_bit k h (X.2 (Fin.castLE h.rows j)) a).symm
  | some i =>
    by_cases hi : i.val < n
    · left
      refine ⟨(some ⟨i.val,hi⟩,Fin.castLE h.rows j,z),?_⟩
      funext X
      change _ = (word w (masks k h C X.1 j i)).getLsbD a.val
      rw [masks,dite_eq_left hi,cut_bit]
      rfl
    right
    refine ⟨(word w (C j i)).getLsbD a.val,?_⟩
    funext X
    change _ = (word w (masks k h C X.1 j i)).getLsbD a.val
    rw [masks,dite_eq_right hi]

def computes (F : Batch l → System k) (b : ℕ) :=
  Builds raw (pull (trimRows k l ∘ F) (systemWires k)) b

theorem feed_size (hk : 1 ≤ k) (h : Fit k l) (C : Tbl) (F : Batch l → System k)
    (b : ℕ) (hf : computes k F b) :
    Builds raw (pull (feed k h C F) (shortWires k)) (b + systemCost.eval k) := by
  have ht := (bundle (top_size k)).subst (trimRows k l ∘ F)
  have hs := (public_gates k h C).parallel (hf.series ht)
  rw [zero_add,Disclosure.Selective.Counts.high_width k hk] at hs
  simp only [systemCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  simpa only [shortWires,pull,Set.image_union,Set.image_image,Function.comp_def,feed,
    Disclosure.Selective.Counts.high_width k hk] using! hs

theorem recover_size (hk : 1 ≤ k) (h : Fit k l) (C : Tbl) (F : Batch l → System k)
    (g : ShortSolver k) (b c : ℕ) (hf : computes k F b)
    (hg : ∀ i, Builds (shortWires k) {fun x ↦ g x i} c) :
    efficient l (recover k h C F g) (b + systemCost.eval k + c) := by
  intro i
  simpa only [pull,Set.image_singleton] using!
    (feed_size k hk h C F b hf).series ((hg (Fin.castLE h.cols i)).subst (feed k h C F))

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
