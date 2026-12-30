import FormalProof4FHE.LWE.GSWOneCircularBridgeParitySecurity

/-! # The public pad in the original fresh stored game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OuterLWE (value)

open NativeXor (Fits)

open NativeFlip (retryCost)

open Tangent.Clique.Direct
open Tangent.Clique.Direct.Complement (applyTo publicMap)
open Tangent.Clique (guessAt)

/-! ## A public one-time pad for the messages of the complete stored key -/

section
variable (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k
local notation "trial" s:arg => Tangent.Twin.fixed (noise k) (count k) s

/-- Fix the binary secret and the messages of all controls before sampling the stored view. -/
noncomputable def atKey (D : offer) (s x : Ks) :=
  score (trial s) (Complement.mark g pub D x)

theorem translated (D : offer) (s x : Ks) :
    atKey k D s x = value k µ D s (stamp g pub x) := rfl

noncomputable def conditional (T : Rows) (D : offer) :=
  𝔼 s, atKey k D s (guessAt s T)

noncomputable def real (D : Joint) := 𝔼 T, conditional k T (D T)

noncomputable def blind (D : Joint) := 𝔼 T, 𝔼 x, 𝔼 s, atKey k (D T) s x

noncomputable def uniform (D : Joint) := 𝔼 T, score fair (D T)

def read (F : offer) : Joint := fun T ↦ applyTo g pub F T

def pad (s x : Ks) : Rows := (guessAt s).symm x

theorem actual (D : Joint) : real k D = 𝔼 s, 𝔼 x, atKey k (D (pad k s x)) s x := by
  unfold real conditional
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ Fintype.expect_equiv (guessAt s) _ _ fun T ↦ ?_
  simp only [pad,Equiv.symm_apply_apply]

theorem message (s x : Ks) (i : I) : i ∈ pad k s x ↔ s i ≠ x i := by
  have he : NativeSpan.flipAt s (pad k s x) = x := by
    rw [← NativeFlip.guess_eq,pad,Equiv.apply_symm_apply]
  have hh := congrFun he i
  by_cases h : i ∈ pad k s x <;> cases ha : s i <;> cases hb : x i <;>
    simp_all [NativeSpan.flipAt]

theorem transfer (T : Rows) (D : offer) :
    |score realView (read k D T) - conditional k T D| ≤ retryCost k := by
  have hh : |Complement.publicGap µ g pub D T - Complement.response µ g pub D T| ≤
      retryCost k := Complement.transfer g pub D (radiusAt k) (retries k) T
  rw [Complement.publicGap,Complement.zero_score,Complement.response] at hh
  simp only [Complement.gap,Finset.expect_sub_distrib,sub_sub_sub_cancel_right] at hh
  exact hh

end

/-! ## Undoing the public change on every stored control -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "R" => ZMod (modulus k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k
local notation "trial" s:arg => Tangent.Twin.fixed (noise k) (count k) s

theorem twice (T : Rows) (s : Ks) : guessAt (guessAt s T) T = s := by
  funext i
  rw [NativeFlip.guess_eq,NativeFlip.guess_eq]
  by_cases h : i ∈ T <;> simp [NativeSpan.flipAt,h]

theorem invert (T : Rows) (X : Obs) :
    Complement.negateRows g pub T (Complement.negateRows g pub T X) = X := by
  have he (a : Option (Fin N × R)) (x : R) : Flip.reflect a (Flip.reflect a x) = x := by
    unfold Flip.reflect
    cases a <;> simp
  exact Prod.ext (funext fun _ ↦ funext fun _ ↦ he _ _) (funext fun _ ↦ he _ _)

theorem double (T : Rows) (D : offer) :
    score realView (read k (read k D T) T) = score realView D := by
  rw [Complement.real_score,Complement.real_score]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (score (trial s))
  funext X
  simp only [Complement.mark,liftObserver,read,applyTo,publicMap,readView_storeTranscript,
    Complement.transform,twice,invert]

theorem installed (F : offer) :
    |score realView F - real k (read k F)| ≤ retryCost k := by
  rw [real,← Finset.expect_const (ι := Rows) Finset.univ_nonempty (score realView F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_)
  have ht := transfer k T (read k F T)
  rw [double] at ht
  exact ht

theorem reference (F : offer) : uniform k (read k F) = score fair F := by
  simp only [uniform,read,NativeFlip.ideal_apply,Finset.expect_const Finset.univ_nonempty]

def Fits (D : Joint) (p : ℕ) := ∀ T, Mixture wire (D T) p

theorem build (P : Polynomial ℕ) {F : offer} (hf : Mixture wire F (P.eval k)) :
    Fits k (read k F) ((NativeFlip.cost P).eval k) :=
  NativeFlip.public_gates k P F hf

noncomputable def bias (D : Joint) := |blind k D - uniform k D|
noncomputable def gap (D : Joint) := |real k D - blind k D|

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredPad
