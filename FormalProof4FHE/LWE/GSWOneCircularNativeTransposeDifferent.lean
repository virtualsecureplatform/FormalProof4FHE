import FormalProof4FHE.LWE.GSWOneCircularNativeTransposePair

/-! # Uniformity for one hidden row and the explicit linear maps -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTranspose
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open NativeHints (translated)

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Key" => Bits n → BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Both" => BatchTranscript (ZMod q) n m →
  BatchTranscript (ZMod q) n m → ProbComp Bool
open NativePublic (rowMask row_phase offset miss run)
open NativeParity (accept)

/-- The row read from the first response is hidden, but the
difference in the same row stays available. -/
def Omits (i : Fin n) (F : Both) := ∀ W (v : Body), F (W-(rowMask i v,0)) = F W

theorem move (g : Key) (t : K) (W : Raw) (i : Fin n) (v : Body) :
    shift g t (W-(rowMask i v,0)) = offset i (t i) v + shift g t W := by
  change ((g t).1 - (W.1 - rowMask i v),
    (g t).2 - binaryEmbed t ᵥ* (W.1 - rowMask i v)) = _
  simp only [NativePublic.offset,shift,Prod.mk_add_mk,vecMul_sub,row_phase]
  congr 1 <;> abel

variable [NeZero q]

theorem shifted_eq (χ : ProbComp Q) (s : K) (Z : Raw) (F : Test) :
    shifted χ s Z (accept F) = run χ s Z F := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

theorem pad_shift (χ : ProbComp Q) (g : Key) (s t : K) {i : Fin n}
    (F : Both) (hf : Omits i F) (v : Body) :
    (𝔼 W, run χ s (NativePublic.offset i (t i) v + shift g t W) (F W)) =
      𝔼 W, run χ s (shift g t W) (F W) := by
  refine Fintype.expect_equiv (Equiv.subRight (rowMask i v,0)) _ _ fun W ↦ ?_
  rw [Equiv.subRight_apply,hf W v,move]

theorem different (χ : ProbComp Q) (g : Key) (T : Box) (s t : K) {i : Fin n} (h : t i ≠ s i)
    (F : Both) (hf : Omits i F) :
    responses χ g T s t (fun W ↦ accept (F W)) = 𝔼 W, score ($ᵗ Raw) (F W) := by
  have hh : t i = !(s i) := by
    revert h
    cases t i <;> cases s i <;> decide
  have ha (W : Raw) :
      score ($ᵗ Raw) (F W) =
        𝔼 v, run χ s (NativePublic.offset i (t i) v + shift g t W) (F W) := by
    rw [hh]
    exact (miss χ s i (shift g t W) (F W)).symm
  rw [responses_eq]
  simp only [shifted_eq,ha]
  conv_rhs => rw [Finset.expect_comm]
  simp only [pad_shift χ g s t F hf,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Matrix form of the two responses -/

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Key" => Bits n → BatchTranscript (ZMod q) n m
local notation "Place" => Option (Fin n)
local notation "Square" => Matrix (Option (Fin n)) (Option (Fin n)) (ZMod q)

def point (s : K) : Place → Q := fun a ↦ a.elim 1 (binaryEmbed s)

def word (W : Raw) (c : Fin m) : Place → Q := fun a ↦ a.elim (W.2 c) (fun i ↦ W.1 i c)

def matrix (T : Box) (W : Raw) (A : Mask) (c : Fin m) : Square :=
  Matrix.of fun a b ↦ match a,b with
    | none,none => W.2 c
    | none,some j => A j c
    | some i,none => W.1 i c
    | some i,some j => T i j c

def signed (X : Raw) (c : Fin m) : Place → Q := fun a ↦ a.elim (-(X.2 c)) (fun i ↦ X.1 i c)

theorem row_linear (T : Box) (W : Raw) (A : Mask) (s : K) (e : Body) (c : Fin m) :
    word (row T W A s e) c = matrix T W A c *ᵥ point s + Pi.single none (e c) := by
  funext i
  cases i <;> simp [word,row,matrix,times,point,vecMul,mulVec,dotProduct,Fintype.sum_option,mul_comm]

theorem col_linear (g : Key) (T : Box) (W : Raw) (A : Mask) (s : K) (c : Fin m) :
    word (col g T W A s) c = (matrix T W A c)ᵀ *ᵥ point s + signed (g s) c := by
  funext i
  cases i <;> simp [word,col,matrix,transposed,point,signed,vecMul,mulVec,dotProduct,
    Fintype.sum_option,mul_comm,sub_eq_add_neg,Function.swap]

end

/-! ## The public gadget matrix -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Q" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Box" => Fin (dimension k) → Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "Mask" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "Square" => Matrix (Option (Fin (dimension k))) (Option (Fin (dimension k)))
  (ZMod (modulus k))

/-- A public matrix with at most one nonzero coefficient per column of the key. -/
def gadget (c : Col) : Square :=
  Matrix.of fun x y ↦ match NativePad.field k c with
    | none => 0
    | some (i,v,l) =>
      if Fin.cases none some v = x then
        if y = some i then (if x = none then -(2:Q)^l.val else (2:Q)^l.val) else 0
      else 0

theorem gadget_mul (s : Ks) (c : Col) : gadget k c *ᵥ point s = signed (mark s) c := by
  rw [← NativePad.mark_stamp]
  funext x
  cases h : NativePad.field k c with
  | none =>
    cases x <;> simp [gadget,mulVec,dotProduct,signed,NativePad.markBatch,NativePad.mark,h]
  | some a =>
    obtain ⟨i,v,l⟩ := a
    by_cases hh : Fin.cases none some v = x <;>
      cases x <;> simp [gadget,mulVec,dotProduct,signed,NativePad.markBatch,NativePad.mark,
        h,hh,point,NativePad.message,ite_mul,mul_comm]

theorem transposed_linear (T : Box) (W : Obs) (A : Mask) (s : Ks) (c : Col) :
    word (col mark T W A s) c = ((matrix T W A c)ᵀ + gadget k c) *ᵥ point s := by
  rw [col_linear,add_mulVec,gadget_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTranspose
