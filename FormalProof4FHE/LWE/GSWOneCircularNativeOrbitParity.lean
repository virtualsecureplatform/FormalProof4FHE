import FormalProof4FHE.LWE.GSWOneCircularNativeDiagonalProtocol

/-! # Second moments from a single parity of the encryption secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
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
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Two independent evaluations on exactly the same key -/

section

open Tangent.Clique.Direct.Reorder.Block.Fixed (both both_eq)
open Sketch (accept)
variable {U : Type} {f g : U → ProbComp Bool} {A : Signals U} {a b : ℕ}

def jointly (d e : U → ProbComp Bool) (Y : U) := both d e Y Y

theorem agree (d e : U → ProbComp Bool) (Y : U) :
    accept (jointly d e Y) = accept (d Y) * accept (e Y) :=
  both_eq _ _ _ _

theorem jointly_size (hd : Mixture A f a) (he : Mixture A g b) :
    Mixture A (jointly f g) (a+b+1) := by
  obtain ⟨I,hI,p,F,hp,hs,hf,h₁⟩ := hd
  obtain ⟨J,hJ,q,G,hq,ht,hg,h₂⟩ := he
  refine ⟨I × J,inferInstance,fun ij ↦ p ij.1 * q ij.2,
    fun ij Y ↦ F ij.1 Y && G ij.2 Y,fun _ ↦ mul_nonneg (hp _) (hq _),?_,
    fun ij ↦ combine (hf ij.1) (hg ij.2) Bool.and,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ht,mul_one,hs]
  intro Y
  rw [agree,h₁,h₂,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [and_eq]
  ring

def whenFalse (d : U → ProbComp Bool) (c : Bool) : U → ProbComp Bool :=
  if c then fun _ ↦ pure false else d

theorem whenFalse_size (hd : Mixture A f a) (c : Bool) :
    Mixture A (whenFalse f c) a := by
  cases c
  · exact hd
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ false,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _),?_⟩
  intro Y
  simp [whenFalse]

end

/-! ## Expanding the squared coefficient without a second key -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Store" => StoredParity.Circuit.View k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "Law" => NativeMeasure.law k
local notation "Rate" => Bits (dimension k) → ViewObserver k
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
local notation "bitTest" => Bool → ViewObserver k
local notation "Xor" a:arg b:arg => (Parity.combine a b)

def actual (Z : Label) : Seen := fun s ↦ NativeHints.translated k s (Z s)

noncomputable def point (d : Rate) (s : Ks) (Y : Store) :=
  probe s (fun x ↦ accept (d x Y))

noncomputable def second (V : Seen) (d : Rate) :=
  𝔼 s, expectation (V s) fun Y ↦ (point k d s Y)^2

noncomputable def pairScore (V : Seen) (d : Rate) (x y : Ks) :=
  𝔼 s, sign s (Xor x y) * score (V s) (jointly (d x) (d y))

theorem law_eq (Z : Label) (s : Ks) (d : offer) :
    score (actual k Z s) d = Law Z s d := by
  simp only [actual,NativeHints.translated,score,PartialSearch.event,expectation_map,
    law,NativePublic.run,liftObserver]

theorem as_expectation (Y : ProbComp (Store)) (d : offer) :
    score Y d = expectation Y (fun y ↦ accept (d y)) := PartialSearch.event _ _

theorem point_square (d : Rate) (s : Ks) (Y : Store) :
    (point k d s Y)^2 =
      𝔼 x, 𝔼 y, sign s (Xor x y) * accept (jointly (d x) (d y) Y) := by
  rw [point,NativeDiagonal.probe,sq,Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
  rw [agree,NativeBias.character]
  ring

theorem expansion (V : Seen) (d : Rate) :
    second k V d = 𝔼 x, 𝔼 y, pairScore k V d x y := by
  simp only [second,point_square,HelperEntropy.exchange,expectation_const_mul,pairScore,as_expectation]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun x _ ↦ Finset.expect_comm _ _ _

def checkPair (d : Rate) (x y : Ks) : bitTest :=
  whenFalse (jointly (d x) (d y))

theorem check_eq (Y : ProbComp (Store)) (d : offer) (v : Bool) :
    score Y (whenFalse d v) = if v then 0 else score Y d := by
  cases v
  · rfl
  simp [whenFalse,as_expectation,Sketch.accept,expectation_const]

theorem pairScore_eq (Z : Label) (d : Rate) (x y : Ks) :
    |pairScore k (actual k Z) d x y| =
      2 * fairGap k Z (Xor x y) (checkPair k d x y) := by
  rw [fairGap,← Finset.expect_sub_distrib,← abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← abs_mul,Finset.mul_expect,pairScore]
  apply congrArg (fun a : ℝ ↦ |a|)
  apply Finset.expect_congr rfl
  intro s _
  rw [NativeColumn.fair_coin false]
  simp only [checkPair,← law_eq,check_eq,NativeDiagonal.signs]
  cases parity (Xor x y) s <;> simp <;> ring

end

/-! ## Bounding the second moment by one random parity experiment -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Rate" => Bits (dimension k) → ViewObserver k
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
local notation "family" => Bits (dimension k) → Bool → ViewObserver k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def oneBit (d : Rate) (x : Ks) : family :=
  fun z ↦ checkPair k d x (Parity.combine x z)

theorem row_bound (Z : Label) (d : Rate) (x : Ks) :
    (𝔼 y, pairScore k (actual k Z) d x y) ≤ 2 * randomGap k Z (oneBit k d x) := by
  refine (Finset.expect_le_expect fun y _ ↦ le_abs_self _).trans ?_
  rw [randomGap,Finset.mul_expect]
  refine le_of_eq (Fintype.expect_equiv (Parity.flipBy x) _ _ ?_)
  intro y
  rw [pairScore_eq]
  have he : Parity.combine x (Parity.flipBy x y) = y := (Parity.flipBy x).left_inv _
  simp only [oneBit,he]
  rfl

theorem second_bound (Z : Label) (d : Rate) :
    ∃ x, second k (actual k Z) d ≤ 2 * randomGap k Z (oneBit k d x) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun x ↦ 2 * randomGap k Z (oneBit k d x)) Finset.univ_nonempty
  refine ⟨x,?_⟩
  rw [expansion]
  exact Finset.expect_le Finset.univ_nonempty fun y hy ↦
    (row_bound k Z d y).trans (hx y hy)

theorem oneBit_size {r : ℕ} (d : Rate) (hd : ∀ x, Mixture S (d x) r) (x z : Ks) (b : Bool) :
    Mixture S (oneBit k d x z b) (r+r+1) :=
  whenFalse_size (jointly_size (hd _) (hd _)) _

def Hidden (Z : Marks) :=
  ∀ (P : Polynomial ℕ) (d : ∀ i, Bits (dimension i) → ViewObserver i),
    NativeMeasure.Budget P d →
      negligible (fun i ↦ ENNReal.ofReal (second i (actual i (Z i)) (d i)))

theorem hidden {Z : Marks} (hz : Hides Z) : Hidden Z := by
  intro P d hd
  choose x hx using fun i ↦ second_bound i (Z i) (d i)
  have hh := NativeMeasure.random_secure hz (P+P+1)
    (fun i ↦ oneBit i (d i) (x i)) (fun i z b ↦ by
      rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
      exact oneBit_size i _ (hd i) _ z b)
  refine negligible_of_le ?_ (scaled 2 hh)
  intro i
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hx i)

theorem zero_hidden (hl : Hard dimension) : Hidden 0 := hidden (NativeMeasure.zero_hides hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
