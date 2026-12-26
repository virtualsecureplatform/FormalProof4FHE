import FormalProof4FHE.LWE.GSWOneCircularNativeParityColumn

/-! # Two linear responses using transposed masks -/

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
local notation "IID" => ProbComp.sampleIID m

/-- Each column indexes its own hidden square matrix
with top-left entry h, first row A, first column W and interior T.
The secret has a leading one. The body is the top entry of a response. -/
def times (T : Box) (s : K) : Mask :=
  Matrix.of fun i ↦ binaryEmbed s ᵥ* T i

def transposed (T : Box) (t : K) : Mask :=
  Matrix.of fun j c ↦ ∑ i, (binaryEmbed t i : Q) * T i j c

theorem exchange (T : Box) (s t : K) :
    binaryEmbed s ᵥ* transposed T t = binaryEmbed t ᵥ* times T s := by
  funext c
  simp only [vecMul,dotProduct,transposed,times,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- Multiplication by the first secret, with fresh noise in the top entry. -/
def row (T : Box) (W : Raw) (A : Mask) (s : K) (e : Body) : Raw :=
  (W.1 + times T s,W.2 + binaryEmbed s ᵥ* A + e)

/-- Multiplication by the second secret after transposition.
The public gadget coefficients add to the lower rows and subtract
from the top row. -/
def col (g : Key) (T : Box) (W : Raw) (A : Mask) (t : K) : Raw :=
  (A + transposed T t + (g t).1,W.2 + binaryEmbed t ᵥ* W.1 - (g t).2)

/-- Reorder the two response vectors as the difference and the unused entries. -/
def readPair (U V : Raw) : Raw × Raw :=
  ((U.1,V.2),(V.1-U.1,U.2-V.2))

def pack : Raw × Raw ≃ Raw × Raw where
  toFun X := readPair X.1 X.2
  invFun X := ((X.1.1,X.2.2+X.1.2),(X.2.1+X.1.1,X.1.2))
  left_inv X := by simp [readPair]
  right_inv X := by simp [readPair]

def update (g : Key) (T : Box) (s t : K) : Raw ≃ Raw where
  toFun W := (W.1 + times T s,W.2 + binaryEmbed t ᵥ* W.1 - (g t).2)
  invFun W := (W.1 - times T s,W.2 + (g t).2 - binaryEmbed t ᵥ* (W.1 - times T s))
  left_inv W := by simp
  right_inv W := by simp

def shift (g : Key) (t : K) (W : Raw) : Raw :=
  ((g t).1-W.1,(g t).2-binaryEmbed t ᵥ* W.1)

theorem equation (g : Key) (T : Box) (W : Raw) (A : Mask) (s t : K) (e : Body) :
    readPair (row T W A s e) (col g T W A t) =
      (update g T s t W, (A + transposed T t,binaryEmbed s ᵥ* (A + transposed T t) + e) +
        shift g t (update g T s t W)) := by
  simp only [readPair,row,col,shift,update,Equiv.coe_fn_mk,
    Prod.mk_add_mk,vecMul_add,exchange]
  congr 2 <;> abel

theorem same (g : Key) (s : K) (W : Raw) (A : Mask) (e : Body) :
    (A,binaryEmbed s ᵥ* A + e) + shift g s W =
      (A-W.1,binaryEmbed s ᵥ* (A-W.1) + e) + g s := by
  apply Prod.ext <;> simp only [shift,Prod.fst_add,Prod.snd_add,vecMul_sub] <;> abel

end

/-! ## Averaging over the hidden first row and column -/

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Key" => Bits n → BatchTranscript (ZMod q) n m
local notation "IID" => ProbComp.sampleIID m
variable [NeZero q]
local notation "Pay" => BatchTranscript (ZMod q) n m → BatchTranscript (ZMod q) n m → ℝ

/-- A hidden matrix per column. The interior can be fixed and public.
The observer sees the two responses in the reversible representation. -/
noncomputable def responses (χ : ProbComp Q) (g : Key) (T : Box) (s t : K) (D : Pay) :=
  𝔼 W : Raw, 𝔼 A : Mask, expectation (IID χ) fun e ↦
    Function.uncurry D (readPair (row T W A s e) (col g T W A t))

noncomputable def shifted (χ : ProbComp Q) (s : K) (Z : Raw) (D : Raw → ℝ) :=
  𝔼 A : Mask, expectation (IID χ) fun e ↦ D ((A,binaryEmbed s ᵥ* A + e)+Z)

theorem responses_eq (χ : ProbComp Q) (g : Key) (T : Box) (s t : K) (D : Pay) :
    responses χ g T s t D = 𝔼 W, shifted χ s (shift g t W) (D W) := by
  unfold responses shifted
  refine Fintype.expect_equiv (update g T s t) _ _ fun W ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (transposed T t)) _ _ fun A ↦ ?_
  simp only [equation]
  rfl

theorem centered (χ : ProbComp Q) (g : Key) (s : K) (W : Raw) (D : Raw → ℝ) :
    shifted χ s (shift g s W) D = shifted χ s (g s) D := by
  unfold shifted
  refine Fintype.expect_equiv (Equiv.subRight W.1) _ _ fun A ↦ ?_
  simp only [same]
  rfl

theorem diagonal (χ : ProbComp Q) (g : Key) (T : Box) (s : K) (D : Pay) :
    responses χ g T s s D = 𝔼 W, shifted χ s (g s) (D W) := by
  rw [responses_eq]
  exact Finset.expect_congr rfl fun W _ ↦ centered χ g s W (D W)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTranspose
