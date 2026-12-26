import FormalProof4FHE.LWE.GSWOneCircularNativePivotWords

/-! # Changing and fixing diagonal mask bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePivot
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

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativePatch (patch put)
open NativeOrientation (pivot select)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Changing low mask bits at fixed secret and fixed plaintext -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Q" => ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "q" => modulus k
local notation "Masks" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "R" => wideRadius k
local notation "t" => retries k
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) 1

local notation "Pos" => Fin (dimension k)
local notation "pin" => NativeOrientation.pivot k

local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "IID" => ProbComp.sampleIID (count k) (fresh k)

theorem zero_bound : (mag (0 : Q)).natAbs ≤ 1 := by
  simpa using (centeredRepr_natCast_natAbs_le («q» := q) 0).trans (by decide : 0 ≤ 1)

theorem entry_cost (A : Cells) (w : Ks) (X : Masks) (i : Pos) (c : Col) :
    (mag (X i c - turn k A w X i c)).natAbs ≤ 1 := by
  simp only [turn,revise]
  split_ifs
  · exact swap_bound _ _
  all_goals simp [zero_bound]

def delta (s : Ks) (A : Cells) (w : Ks) (X : Masks) : Body :=
  binaryEmbed s ᵥ* X - binaryEmbed s ᵥ* turn k A w X

theorem delta_cost (s : Ks) (A : Cells) (w : Ks) (X : Masks) (c : Col) :
    (mag (delta k s A w X c)).natAbs ≤ 1 := by
  rw [delta,← vecMul_sub,vecMul,dotProduct]
  by_cases h : ∃ i, pin i = c
  · obtain ⟨i,rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · cases hi : s i
      · simp [binaryEmbed,hi,zero_bound]
      simpa [binaryEmbed,hi] using entry_cost k A w X i (pin i)
    · intro j _ hj
      have hh : pin i ≠ pin j := fun e ↦ hj (pivot_inj k e.symm)
      simp [turn,revise,hh]
    · simp
  · have he (i : Pos) : c ≠ pin i := fun e ↦ h ⟨i,e.symm⟩
    simp [turn,revise,he,zero_bound]

theorem pointwise (s : Ks) (A : Cells) (w : Ks) (X : Masks) (v : Body) (F : Test) :
    |(expectation IID fun e ↦ Pr[= true | F (turn k A w X,binaryEmbed s ᵥ* X + e + v)].toReal) -
      expectation IID fun e ↦
        Pr[= true | F (turn k A w X,binaryEmbed s ᵥ* turn k A w X + e + v)].toReal| ≤ δ := by
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood R t 1 (binaryEmbed s ᵥ* turn k A w X) (delta k s A w X)
      (delta_cost k s A w X) (fun y ↦ F (turn k A w X,y+v)))
  simp only [PartialSearch.event,delta,add_sub_cancel] at ht
  exact ht

theorem change_bound (s : Ks) (Z : Obs) (A : Cells) (w : Ks) (F : Test) :
    |run (fresh k) s Z (F ∘ change k A w) - run (fresh k) s Z F| ≤ δ := by
  rw [offset_run,offset_run (fresh k) s Z F]
  let G := fun X : Masks ↦ expectation IID fun e ↦
    Pr[= true | F (X,binaryEmbed s ᵥ* X + e + offset s Z)].toReal
  have he : (𝔼 X, G X) = 𝔼 X, G (turn k A w X) :=
    (Fintype.expect_equiv ((turn_twice k A w).toPerm _) _ G fun _ ↦ rfl).symm
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,Prod.mk_add_mk,
    add_zero,Function.comp_apply,change]
  rw [show (𝔼 X : Masks, expectation IID fun e ↦
    Pr[= true | F (X,binaryEmbed s ᵥ* X + e + offset s Z)].toReal) = 𝔼 X, G (turn k A w X) from he]
  exact uniform_average _ _ fun X ↦ pointwise k s A w X _ F

end

/-! ## Stored observers with cleared or normalized inputs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Cells" => Finset (Fin (dimension k))
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)

def wipe (A : Cells) (d : offer) : offer := fun Y ↦ d (save (clear k A (loadView Y)))

def read (A : Cells) (d : offer) : offer := fun Y ↦ d (save (normal k A (loadView Y)))

end

/-! ## Writing fixed pivot bits requires only wires and constants -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Q" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "W" => width k
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)

local notation "Pos" => Fin (dimension k)
local notation "pin" => NativeOrientation.pivot k

open NativeOrientation (mux pairSignals prepend)
local notation "cells" => Index N M W

def place (A : Cells) (z : Ks) (X : Obs) : Obs :=
  (revise k A (fun i x ↦ write k x (z i)) X.1,X.2)

theorem place_word (A : Cells) (z : Ks) (X : Obs) (i : Pos) (c : Col) :
    (place k A z X).1 i c =
      if i ∈ A ∧ c = pin i then write k (X.1 i c) (z i) else X.1 i c := rfl

theorem place_normal (A : Cells) (X : Obs) :
    place k A (flags k A X.1) (normal k A X) = X + shift k A (flags k A X.1) := by
  refine Prod.ext ?_ rfl
  ext i c
  rw [place_word]
  split
  next h =>
    obtain ⟨hi,rfl⟩ := h
    simp only [normal,shift,Prod.fst_add,Matrix.add_apply,patch_pivot,add_zero,clear,erase,
      revise,hi,and_self,ite_true,flags,write_twice,write_low]
  next h =>
    simp only [normal,clear,erase,Prod.fst_add,Matrix.add_apply,revise,ite_eq_right h]

theorem high_write (x : Q) (z : Bool) (i : Fin W) (hi : i.val ≠ 0) :
    (word W (write k x z)).getLsbD i = (word W x).getLsbD i := by
  rw [← high_fixed k (write k x z) i hi,write_twice,high_fixed k x i hi]

theorem bottom_write (x : Q) (z : Bool) :
    (word W (write k x z)).getLsbD 0 = z := by
  have hw : 0 < W := by unfold width scale; positivity
  simp only [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,
    decide_eq_true hw,Bool.true_and]
  exact low_write k x z

theorem place_bit (A : Cells) (z : Ks) (j : cells) :
    Builds S {fun Y ↦ bit j (place k A z (loadView Y))} 0 := by
  have h : Builds S {fun Y ↦ bit j (loadView Y)} 0 :=
    single ⟨_,⟨j,rfl⟩,rfl⟩
  rcases j with ⟨_|i,c,b⟩
  · exact h
  by_cases hi : i ∈ A ∧ c = pin i
  · simp only [bit,place_word,ite_eq_left hi]
    by_cases hb : b.val = 0
    · simp only [hb,bottom_write]
      exact Builds.constant _ _
    · simp only [high_write k _ _ _ hb]
      exact h
  · simp only [bit,place_word,ite_eq_right hi]
    exact h

theorem place_size (A : Cells) (z : Ks) :
    Builds S (pull (fun Y ↦ save (place k A z (loadView Y))) S) 0 := by
  have he : pull (fun Y ↦ save (place k A z (loadView Y))) S =
      Set.range (fun j : cells ↦ fun Y ↦ bit j (place k A z (loadView Y))) := by
    unfold StoredParity.Circuit.wires stored pull batch
    rw [Set.image_image,← Set.range_comp]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  simpa only [mul_zero] using bank _ (place_bit k A z)

theorem wipe_size (A : Cells) {d : offer} {r : ℕ} (hd : Mixture S d r) :
    Mixture S (wipe k A d) r := by
  have h := prepend hd (place_size k A (fun _ ↦ false))
  rw [zero_add] at h
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePivot
