import FormalProof4FHE.LWE.GSWOneCircularAlternatingHintSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeTableBaseline

/-! # An alternating observation with one fixed coordinate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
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
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

/-! ## Reading the free entries of an alternating response -/

section

def attachOne {d : ℕ} (s : Bits d) : Bits (d+1) := Fin.cons true s

section

variable {p d n : ℕ} [NeZero p]
local notation "I" => Fin d
local notation "Mask" => Matrix (Fin d) (Fin n) (ZMod p)
local notation "Body" => Fin n → ZMod p
local notation "Vec" => Fin n → Fin (d+1) → ZMod p
local notation "Box" => Fin n → Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s

omit [NeZero p] in
theorem head (s : Bits d) : (key s) 0 = 1 := by
  simp [attachOne,binaryEmbed]

omit [NeZero p] in
theorem tail (s : Bits d) (i : I) : (key s) i.succ = (bits s) i := by
  simp [attachOne,binaryEmbed]

def raw (s : Bits d) (T : Box) : Vec :=
  fun c ↦ (T c - (T c)ᵀ) *ᵥ (key s)

def tailMask (s : Bits d) (T : Box) : Mask := of fun i c ↦ -raw s T c i.succ

def headRow (x : Body) (A : Mask) : Vec := fun c ↦ Fin.cons (x c) (fun i ↦ A i c)

def shift (A : Mask) : Box := fun c ↦ of fun i j ↦
  Fin.cases 0 (fun t ↦ if j = 0 then -A t c else 0) i

omit [NeZero p] in
theorem raw_add (s : Bits d) (T U : Box) :
    raw s (T+U) = raw s T + raw s U := by
  funext c
  simp only [raw,Pi.add_apply,transpose_add,add_sub_add_comm,add_mulVec]

omit [NeZero p] in
theorem tail_shift (s : Bits d) (A : Mask) :
    tailMask s (shift A) = A := by
  ext i c
  simp only [tailMask,of_apply,raw,mulVec,dotProduct,Fin.sum_univ_succ,
    Matrix.sub_apply,transpose_apply,shift,Fin.cases_zero,Fin.cases_succ,ite_true,
    Fin.succ_ne_zero,ite_false,head,sub_zero,zero_mul,mul_one,Finset.sum_const_zero,
    add_zero,neg_neg,sub_self]

omit [NeZero p] in
theorem translate (s : Bits d) (T : Box) (A : Mask) :
    tailMask s (T + shift A) = tailMask s T + A := by
  have h := tail_shift s A
  conv_rhs => rhs; rw [← h]
  ext i c
  simp [tailMask,raw_add,add_comm]

omit [NeZero p] in
theorem reconstruct (s : Bits d) (T : Box) :
    raw s T = headRow ((bits s) ᵥ* tailMask s T) (-(tailMask s T)) := by
  funext c j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have h : (key s) ⬝ᵥ raw s T c = 0 :=
      AlternatingHint.alternating (key s) (T c)
    rw [dotProduct,Fin.sum_univ_succ,head,one_mul] at h
    simp only [tail] at h
    simp only [headRow,Fin.cons_zero,vecMul,dotProduct,tailMask,of_apply,mul_neg,
      Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h
  · simp [headRow,tailMask]

theorem translated_mean {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    (φ : A → B) (ψ : B → A) (h : ∀ x y, φ (x + ψ y) = φ x + y) (G : B → ℝ) :
    (𝔼 x, G (φ x)) = 𝔼 y, G y := by
  have hh (y : B) : (𝔼 x, G (φ x + y)) = 𝔼 x, G (φ x) :=
    Fintype.expect_equiv (Equiv.addRight (ψ y)) _ _ (fun x ↦ congrArg G (h x y).symm)
  calc
    _ = 𝔼 y, 𝔼 x, G (φ x + y) := by simp only [hh,Finset.expect_const Finset.univ_nonempty]
    _ = 𝔼 x, 𝔼 y, G (φ x + y) := Finset.expect_comm _ _ _
    _ = _ := by
      have ht (x : A) : (𝔼 y, G (φ x + y)) = 𝔼 y, G y :=
        Fintype.expect_equiv (Equiv.addLeft (φ x)) _ _ fun _ ↦ rfl
      simp only [ht,Finset.expect_const Finset.univ_nonempty]

theorem average (s : Bits d) (F : Vec → ℝ) :
    (𝔼 T : Box, F (raw s T)) =
      𝔼 A : Mask, F (headRow ((bits s) ᵥ* A) (-A)) := by
  let G := fun A : Mask ↦ F (headRow ((bits s) ᵥ* A) (-A))
  have h := translated_mean (A := Box) (B := Mask)
    (tailMask (p := p) (n := n) s) (shift (p := p) (n := n) (d := d))
    (fun x y ↦ translate s x y) G
  refine Eq.trans ?_ h
  exact Finset.expect_congr rfl fun T _ ↦ congrArg F (reconstruct s T)

end

end

/-! ## Both input tables from independent masks with the shared shorter key -/

section

variable {p d n : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Mask" => Matrix (Fin d) (Fin n) (ZMod p)
local notation "Rows" => Matrix (Fin (d+1)) (Fin n) (ZMod p)
local notation "Body" => Fin n → ZMod p
local notation "Known" => BatchTranscript (ZMod p) d n
local notation "Big" => BatchTranscript (ZMod p) (d+1) n
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s

def extend (a : Body) (X : Known) : Big :=
  (rows (headRow a X.1),a+X.2)

def conceal (G : Mask) (X : Known) : Big :=
  (rows (headRow X.2 (-X.1 + G)),0)

def splitMask (n d : ℕ) (R : Type) :
    (Fin n → R) × Matrix (Fin d) (Fin n) R ≃ Matrix (Fin (d+1)) (Fin n) R where
  toFun x := of fun i c ↦ Fin.cons (α := fun _ ↦ R) (x.1 c) (fun j ↦ x.2 j c) i
  invFun A := (A 0,of fun j ↦ A j.succ)
  left_inv x := by
    apply Prod.ext
    · rfl
    ext i j
    simp
  right_inv A := by
    ext i c
    refine Fin.cases rfl (fun j ↦ ?_) i
    simp

def full (p d n : ℕ) :
    (Fin n → ZMod p) × BatchTranscript (ZMod p) d n ≃ BatchTranscript (ZMod p) (d+1) n where
  toFun X := extend X.1 X.2
  invFun Y := (((splitMask n d _).symm Y.1).1,
    (((splitMask n d _).symm Y.1).2,Y.2 - Y.1 0))
  left_inv X := by
    rcases X with ⟨a,A,f⟩
    refine Prod.ext rfl ?_
    apply Prod.ext
    · ext i j
      change headRow a A j i.succ = A i j
      simp [headRow]
    · change a+f-a=f
      abel
  right_inv Y := by
    apply Prod.ext
    · exact (splitMask n d _).apply_symm_apply Y.1
    · change Y.1 0 + (Y.2 - Y.1 0) = Y.2
      abel

omit [NeZero p] in
theorem push (a : Body) (s : Bits d) (A : Mask) (f : Body) :
    extend a (A,(bits s) ᵥ* A + f) =
      (rows (headRow a A),(key s) ᵥ* rows (headRow a A) + f) := by
  refine Prod.ext rfl ?_
  funext j
  change a j + ((bits s) ⬝ᵥ (fun i ↦ A i j) + f j) =
    ((key s) ⬝ᵥ headRow a A j) + f j
  unfold dotProduct
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [headRow,head,tail,Fin.cons_zero,Fin.cons_succ,one_mul,add_assoc]

omit [NeZero p] in
theorem conceal_add (s : Bits d) (A G : Mask) (f : Body) :
    (rows (headRow ((bits s) ᵥ* A) (-A) + headRow f G), (0 : Body)) =
      conceal G (A,(bits s) ᵥ* A + f) := by
  refine Prod.ext ?_ rfl
  ext i j
  change headRow ((bits s) ᵥ* A) (-A) j i + headRow f G j i =
    headRow ((bits s) ᵥ* A + f) (-A + G) j i
  refine Fin.cases rfl (fun z ↦ ?_) i
  simp [headRow]

theorem uniform (F : Big → ℝ) :
    (𝔼 X, F X) = 𝔼 a, 𝔼 Y, F (extend a Y) := by
  have h := Fintype.expect_equiv (full p d n) (fun X ↦ F (extend X.1 X.2)) F (fun _ ↦ rfl)
  exact h.symm.trans (NativePad.avg_prod _)

theorem change (F : Rows → ℝ) :
    (𝔼 X, F X) = 𝔼 a, 𝔼 A, F (rows (headRow a A)) := by
  have h := Fintype.expect_equiv (splitMask n d P)
    (fun X ↦ F (rows (headRow X.1 X.2))) F (fun _ ↦ rfl)
  exact h.symm.trans (NativePad.avg_prod _)

end

end FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
