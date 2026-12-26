import FormalProof4FHE.LWE.GSWOneCircularNativeProjectionGates

/-! # Exact projected uniformity for distinct keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMismatch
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

open NativeExtend (medium)
open NativeCoupled (unwrap mirror response form)
open Sketch (accept)

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "IID" => ProbComp.sampleIID ((n+1)*m)
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
open NativeProjection (read trial)
open NativePublic (run row_phase offset rowMask miss)

def rest (E : Box) (H : Mask) (s t : K) (T : Box) (e f : Long) : Raw :=
  (-H + NativeTranspose.times (mirror E T) t + (unwrap f).1 -
    (NativeTranspose.times T s + (unwrap e).1), (unwrap e).2 - (unwrap f).2)

def remove (t : K) (B : Mask) (R : Raw) : Raw :=
  R - (B,binaryEmbed t ᵥ* B)

theorem split (E : Box) (H : Mask) (s t : K) (A B : Mask) (T : Box)
    (e f : Long) (η : Body) :
    read H (response T A s e,response (mirror E T) B t f) + (0,η) =
      (A,binaryEmbed s ᵥ* A + η) + remove t B (rest E H s t T e f) := by
  apply Prod.ext <;>
    simp only [NativeProjection.read,response,NativeCoupled.expose,NativeCoupled.linear,form,
      remove,rest,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> abel

theorem move (t : K) (B : Mask) (i : Fin n) (v : Body) (R : Raw) :
    remove t (B - rowMask i v) R = offset i (t i) v + remove t B R := by
  unfold remove NativePublic.offset
  rw [vecMul_sub,row_phase]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> abel

variable [NeZero q]

theorem two_masks (χ : ProbComp Q) (s t : K) (h : s ≠ t) (R : Raw) (F : Test) :
    (𝔼 B, run χ s (remove t B R) F) = score ($ᵗ Raw) F := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hb : t i = !(s i) := by
    revert hi
    cases t i <;> cases s i <;> decide
  have step (v : Body) :
      (𝔼 B, run χ s (offset i (t i) v + remove t B R) F) =
      𝔼 B, run χ s (remove t B R) F := by
    refine Fintype.expect_equiv (Equiv.subRight (rowMask i v)) _ _ fun B ↦ ?_
    rw [Equiv.subRight_apply,move]
  rw [← Finset.expect_const (ι := Body) Finset.univ_nonempty (𝔼 B, run χ s (remove t B R) F)]
  conv_lhs => arg 2; ext v; rw [← step v]
  rw [Finset.expect_comm,hb]
  simp only [miss,Finset.expect_const Finset.univ_nonempty]

theorem fixed (χ : ProbComp Q) (E : Box) (H : Mask) (s t : K) (h : s ≠ t)
    (T : Box) (e f : Long) (F : Test) :
    (𝔼 B : Mask, 𝔼 A : Mask, accept (trial χ H F
      (response T A s e,response (mirror E T) B t f))) = score ($ᵗ Raw) F := by
  rw [← two_masks χ s t h (rest E H s t T e f) F]
  simp only [trial,Sketch.accept,PartialSearch.event,split,← NativeTranspose.shifted_eq,
    NativeTranspose.shifted]
  rfl

theorem uniform (χ ψ : ProbComp Q) (E : Box) (H : Mask) (s t : K) (h : s ≠ t) (F : Test) :
    NativeCoupled.sample ψ E (trial χ H F) s t = score ($ᵗ Raw) F := by
  unfold NativeCoupled.sample
  rw [← HelperEntropy.exchange]
  refine Eq.trans ?_ (expectation_const (IID ψ) _)
  refine congrArg (expectation _) (funext fun f ↦ ?_)
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Finset.expect_const (ι := Box) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  simp only [← HelperEntropy.exchange,fixed χ E H s t h,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.NativeMismatch
