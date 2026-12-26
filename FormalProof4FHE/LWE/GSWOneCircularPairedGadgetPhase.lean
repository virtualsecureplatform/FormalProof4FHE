import FormalProof4FHE.LWE.GSWOneCircularPairedSecurityFamily

/-! # Public linear representatives for the quadratic GSW phase -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedGadget

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small width)
open StoredParity.Circuit
open NativeCoupled (mirror layout unwrap unfoldMask response sample common independent)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open Sketch (accept)
open Extrapolate (score)

open NativeLinearHint (test offset coeffs)
open PairedCompression (Covers translated correction)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

/-! ## The label condition in the original stored coordinates -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "takeNoise" => ProbComp.sampleIID (count k) (fresh k)
local notation "noise" => ProbComp.sampleIID ((dimension k+1)*count k) (medium k)

local notation "Wide" => Matrix (Fin (dimension k)) (Fin ((dimension k+1)*count k)) (ZMod (modulus k))
local notation "Test" => NativeCoupled.Test k

/-- Acceptance on an actual stored input after adding the fresh body noise. -/
noncomputable def afterNoise (d : offer) (A : Mask) (b : Body) : ℝ :=
  accept (takeNoise >>= fun z ↦ d (save (A,b+z)))

/-- A secret-dependent translation of just the mask of the stored input. -/
noncomputable def displaced (Z : Box) (d : offer) (s : K) (A : Mask) (b : Body) :=
  afterNoise k d (A + transposed Z s) b

theorem unwrap_sub (v w : Long) : unwrap (v-w) = unwrap v - unwrap w := by
  apply Prod.ext
  · ext i c
    rfl
  rfl

theorem correction_value (Z : Box) (s : K) :
    unwrap (binaryEmbed s ᵥ* correction Z) = (transposed Z s,0) := by
  have h := NativeCoupled.linear (0 : Mask) (PairedCompression.flip Z) s 0
  rw [add_zero] at h
  rw [correction,h]
  apply Prod.ext
  · ext i c
    simp [NativeCoupled.form,unwrap,times,transposed,vecMul,dotProduct,PairedCompression.flip]
  simp [NativeCoupled.form,unwrap]
  rfl

def adjusted (J : Mask) (X Y : Batch) (z : Body) : Obs :=
  ((unfoldMask X.1).1 + (unwrap Y.2).1 - (unwrap X.2).1 - J,(unwrap X.2).2 + z)

def conversion (J : Mask) (d : offer) : Test :=
  fun p ↦ takeNoise >>= fun z ↦ d (save (adjusted k J p.1 p.2 z))

theorem base (d : offer) : conversion k (coeffs k none) d = test k d := rfl

theorem read (J : Mask) (Z : Box) (d : offer) (s : K)
    (B : Mask) (R : Wide) (v w : Long) :
    translated Z (conversion k J d) s B R v w =
      displaced k Z d s
        ((unfoldMask (R - correction Z)).1 + (unwrap w).1 - (unwrap v).1 - J)
        (unwrap v).2 := by
  simp only [translated,PairedCompression.observe,conversion,adjusted,
    unwrap_sub,correction_value,
    Prod.fst_sub,Prod.snd_sub,sub_zero,displaced,afterNoise]
  have h : ∀ A B C D E : Mask, A + B - (C - D) - E = A + B - C - E + D := by
    intros
    abel
  rw [h]

theorem covers_iff (J : Mask) (Z : Box) (d : offer) {I : Type} (z : K → I) :
    Covers Z (conversion k J d) z ↔ ∀ s t, z s = z t → displaced k Z d s = displaced k Z d t := by
  constructor
  · intro h s t he
    funext A b
    let R := layout (A + J, (0 : Box)) + correction Z
    let v := NativeCoupled.flat ((0 : Mask),b)
    have hv : unwrap v = ((0 : Mask),b) := NativeCoupled.flat.symm_apply_apply _
    have hw : (unwrap (0 : Long)).1 = (0 : Mask) := by ext; rfl
    have H := congrFun (congrFun (congrFun (congrFun (h s t he) 0) R) v) 0
    simp only [read,R,add_sub_cancel_right,NativeCoupled.expose,hv,hw,add_zero,sub_zero] at H
    exact H
  intro h s t he
  funext B R v w
  rw [read,read,h s t he]

end

/-! ## Public conversion with an arbitrary constant mask -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeCoupled (index)
open NativeLinearHint (signals first_input second_input fee overhead overhead_eval Efficient)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Mixture pull stored)
local notation "W" => width k
local notation "Stored" => StoredParity.Circuit.wires k
local notation "Pair" =>
  BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)

theorem adjusted_gates (J : Mask) (z : Body) :
    BatchSize (signals k) W (fun p ↦ adjusted k J p.1 p.2 z) (fee k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i c
    simp only [adjusted,unfoldMask,unwrap,Matrix.add_apply,Matrix.of_apply,sub_eq_add_neg]
    exact (plus hq (plus hq
      (plus hq ((first_input k).mask i (index N M (none,c)))
        ((second_input k).body (index N M (some i,c))))
      (negate hq ((first_input k).body (index N M (some i,c)))))
      (constant (-(J i c)))).budget (by unfold fee; omega)
  intro c
  exact (plus hq ((first_input k).body (index N M (none,c))) (constant (z c))).budget
    (by unfold fee; omega)

def store (J : Mask) (z : Body) (p : Pair) := save (adjusted k J p.1 p.2 z)

theorem store_gates (J : Mask) (z : Body) :
    Builds (signals k) (pull (store k J z) Stored) (NativeLinearHint.overhead.eval k) := by
  have h : pull (store k J z) Stored =
      pull (fun p : Pair ↦ adjusted k J p.1 p.2 z) (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull HelperEntropy.signals
    rw [Set.image_image]
    simp only [store,Function.comp_def,GSWMixedStoredView.readView_storeTranscript]
  rw [h,NativeLinearHint.overhead_eval]
  exact bundle (adjusted_gates k J z)

theorem efficient (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (J : ∀ i, PlantedMasks.Mask i) :
    Efficient (fun i ↦ conversion i (J i) (d i)) (NativeLinearHint.overhead+P) := by
  intro i
  rw [Polynomial.eval_add]
  exact IntervalCover.Circuit.randomized (ProbComp.sampleIID (count i) (fresh i)) (store i (J i))
    (d i) (store_gates i (J i)) (hd i)

end

/-! ## Representatives of the same quadratic phase up to a public linear term -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "offer" => ViewObserver k

/-- The common-secret test only uses the quadratic phase up to a linear term. -/
def Represents (Z : Box) (J : Mask) : Prop :=
  ∀ s : K, binaryEmbed s ᵥ* times Z s - binaryEmbed s ᵥ* J =
    binaryEmbed s ᵥ* times (offset k) s - binaryEmbed s ᵥ* coeffs k none

def move (Z : Box) (J : Mask) (s : K) : Mask :=
  (times Z s - J) - (times (offset k) s - coeffs k none)

theorem converted (Z : Box) (J : Mask) (hz : Represents k Z J) (T : Box)
    (A B : Mask) (s : K) (e f : Long) (z : Body) :
    adjusted k J (response T A s e) (response (mirror Z T) B s f) z =
      NativeLinearHint.combine k (response T (A + move k Z J s) s e)
        (response (mirror (offset k) T) B s f) z := by
  simp only [NativeLinearHint.combine,adjusted,response,NativeCoupled.expose,NativeCoupled.linear,
    Prod.fst_add,Prod.snd_add,NativeCoupled.form,NativeCoupled.mirror_times,
    move,vecMul_add,vecMul_sub,hz s,sub_self,add_zero]
  apply Prod.ext
  · dsimp
    abel
  rfl

open BoundedMoment (expectation)

theorem common_eq (Z : Box) (J : Mask) (hz : Represents k Z J) (d : offer) :
    common k Z (conversion k J d) = common k (offset k) (test k d) := by
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_congr rfl fun B _ ↦ ?_
  apply congrArg (expectation _)
  funext f
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  apply Fintype.expect_equiv (Equiv.addRight (move k Z J s))
  intro A
  apply congrArg (expectation _)
  funext e
  simp only [Equiv.coe_addRight,test,conversion,converted k Z J hz]

theorem uniform_eq (Z : Box) (J : Mask) (d : offer) :
    NativeCoupled.uniform Z (conversion k J d) =
      NativeCoupled.uniform (offset k) (test k d) := by
  apply Fintype.expect_equiv (Equiv.addRight (coeffs k none - J))
  intro A
  refine Finset.expect_congr rfl fun v _ ↦ Finset.expect_congr rfl fun T _ ↦
    Finset.expect_congr rfl fun B _ ↦ Finset.expect_congr rfl fun w _ ↦ ?_
  have he : A + (coeffs k none - J) + (unwrap w).1 - (unwrap v).1 - coeffs k none =
      A + (unwrap w).1 - (unwrap v).1 - J := by abel
  simp only [conversion,test,NativeLinearHint.combine,adjusted,NativeCoupled.expose,
    Equiv.coe_addRight,he]

theorem gap_eq (Z : Box) (J : Mask) (hz : Represents k Z J) (d : offer) :
    NativeSplitHint.gap k d =
      |common k Z (conversion k J d) - NativeCoupled.uniform Z (conversion k J d)| := by
  rw [NativeSplitHint.gap,common_eq k Z J hz,uniform_eq]

def ShortAt (b : ℕ) (Z : Box) (d : offer) :=
  ∃ (I : Type) (hI : Fintype I) (z : K → I),
    @Fintype.card I hI ≤ b ∧
    ∀ s t, z s = z t → displaced k Z d s = displaced k Z d t

abbrev Short := ShortAt k (PairedCompression.allowance k)

theorem short_iff (Z : Box) (J : Mask) (d : offer) :
    Short k Z d ↔ PairedSecurity.Described k Z (conversion k J d) := by
  simp only [Short,ShortAt,PairedSecurity.Described,covers_iff]

theorem secure (hl : Hard cubic) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (hz : ∀ᶠ i in atTop, ∃ Z J, Represents i Z J ∧ Short i Z (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  classical
  have hh : ∀ i, ∃ Z J, Represents i Z J ∧
      ((∃ T L₀, Represents i T L₀ ∧ Short i T (d i)) → Short i Z (d i)) := by
    intro i
    by_cases h : ∃ T L₀, Represents i T L₀ ∧ Short i T (d i)
    · obtain ⟨T,L₀,ht,hs⟩ := h
      exact ⟨T,L₀,ht,fun _ ↦ hs⟩
    exact ⟨offset i,coeffs i none,fun _ ↦ rfl,fun he ↦ (h he).elim⟩
  choose Z J h using hh
  apply NativeSplitHint.original (raise_dimension fits hl) P d hd
  have ha : PairedSecurity.Available Z (fun i ↦ conversion i (J i) (d i)) :=
    hz.mono fun i hi ↦ (short_iff i _ _ _).mp ((h i).2 hi)
  refine negligible_of_le ?_ (PairedSecurity.secure hl _ Z _ (efficient P d hd J) ha)
  intro i
  rw [gap_eq i (Z i) (J i) (h i).1]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedGadget
