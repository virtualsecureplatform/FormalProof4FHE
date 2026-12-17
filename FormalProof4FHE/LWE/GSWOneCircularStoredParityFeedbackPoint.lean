import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCappedResidual

/-! # Highest-level controls separate the planted guess -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)



open LatticeCrypto TFHE.NoiseBounds
open Rigidity (W high slot valid nativeValid valid_source)
open GSWBinaryRandomization (selfKeyShape selfKeyWeight)
open GSWMixedRandomization (jointShape jointWeight)

def orient : Plan k := fun _ ↦ false

def moved (x : Sample k) (a : Secret k) : Sample k :=
  (x.1,(x.2.1 + delta k (orient k) a,x.2.2))

def passes (x : Sample k) (a t : Secret k) :=
  check (native k) (publicSamples k) (wideRadius k) (moved k x a).2 t

theorem column_value (s a : Secret k) (i j : Fin N) (hj : s j = true) :
    (binaryEmbed s ᵥ* delta k (orient k) a) (slot k i j) =
      if a i then (W k : R) else 0 := by
  change binaryEmbed s ⬝ᵥ (Feedback.column k false (shape (native k) N (publicSamples k) (slot k i j))
    (GSWMixedStoredView.weight (native k) N (publicSamples k) (slot k i j)) a) = _
  simp [slot,shape,GSWMixedStoredView.weight,jointShape,jointWeight,
    selfKeyShape,selfKeyWeight,Feedback.column,TFHE.Gadget.Base.gadget,
    binaryEmbed,hj,W,show (native k).base = 2 from rfl]

theorem diagonal (x : Sample k) (hx : x ∈ support (source k)) :
    passes k x x.1 x.1 = true := by
  apply (Rigidity.Public.correct_iff k (moved k x x.1)).mpr
  intro c
  have hv := valid_source k x hx c
  simp only [moved,actual,Prod.fst_sub,Prod.snd_sub,sub_zero,Pi.sub_apply,
    vecMul_add,Pi.add_apply,Feedback.identity,Pi.neg_apply]
  rwa [show ∀ a b c : R, a - b - (c + -b) = a - c from fun _ _ _ ↦ by abel]

theorem separate (hk : 2 ≤ k) (x : Sample k) (hx : x ∈ support (source k))
    (a : Secret k) (hs : x.1 ≠ Eliminate.origin N)
    (ha : passes k x a x.1 = true) : a = x.1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
  have ht : x.1 j = true := by simpa [Eliminate.origin] using hj
  have hv := (Rigidity.Public.correct_iff k (moved k x a)).mp ha
  funext i
  have hb := (centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add (hv (slot k i j)) (valid_source k x hx (slot k i j)))
  simp only [moved,actual,Prod.fst_sub,Prod.snd_sub,sub_zero,Pi.sub_apply,vecMul_add,
    Pi.add_apply,column_value k x.1 a i j ht] at hb
  have he : Q x.1 (slot k i j) = -(if x.1 i then (W k : R) else 0) := by
    rw [← column_value k x.1 x.1 i j ht,Feedback.identity,Pi.neg_apply,neg_neg]
  rw [he,show ∀ a b c d : R, a - -b - (c + d) - (a-c) = b-d from
    fun _ _ _ _ ↦ by abel] at hb
  have hf := PublicBit.far k hk
  rw [PublicBit.bit,Pi.single_eq_same,show modulus k / 2 = W k by have := Rigidity.half k; omega] at hf
  cases hi : a i <;> cases hu : x.1 i <;>
    simp [hi,hu,centeredRepr_natAbs_neg] at hb ⊢ <;> exact (hf.not_ge hb).elim

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
