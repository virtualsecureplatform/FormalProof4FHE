import FormalProof4FHE.LWE.GSWOneCircularPairAccessSecurity

/-! # A common truncated phase for response-dependent comparisons -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.CommonPhase
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)

/-! ## One truncated phase for every choice of the hidden block -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "Col" => Fin (count k)

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d
local notation "base" => cutoff k

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "C" => phase k Finset.univ
variable (D : ViewObserver k)

def keep (c : Col) : Prop :=
  match address k c with
  | none => True
  | some (_,_,d) => base ≤ d.val

theorem upper (s : Ks) (c : Col) :
    upperPart k T s c = if keep k c then sig s c - body k T s c else 0 := by
  refine NativePad.columns k (P := fun c ↦ upperPart k T s c =
    if keep k c then sig s c - body k T s c else 0) ?_ ?_ c
  · intro j
    simp [NativeHints.upper_public,NativeHints.public_eq]
  intro i j d
  by_cases h : internal k T (i,j)
  · cases j using Fin.cases with
    | zero => simp [internal] at h
    | succ j =>
      have h' : i ∈ T ∧ j ∈ T ∧ i ≠ j := by simpa [internal] using h
      rw [NativeHints.upper_pair k T s i j d h'.1 h'.2.1 h'.2.2,
        NativeHints.level_zero k T s _ d h,sub_zero,← signal_product,at_level]
      have he : keep k (atPair i j d) ↔ base ≤ d.val := by
        simp [keep,NativeHints.address_pair]
      cases hx : s i <;> cases hy : s j <;>
        simp [product,Worst.PublicRelation.Lifted.factor,hx,hy,he]
  rw [NativeHints.upper_elsewhere k T s _ d h,NativeHints.level_eq k T s _ d h]
  simp

def linear (l : NativeHints.Label k T) : Mask :=
  (gadgetBlock k * NativeHints.linear k T l).transpose

theorem linear_body (s : Ks) :
    binaryEmbed s ᵥ* linear k T (record k T s) = body k T s := by
  rw [linear,vecMul_transpose,body,NativeHints.proxy,mulVec_mulVec]

noncomputable def rows (l : NativeHints.Label k T) : Mask := Matrix.of fun i c ↦
  if keep k c then linear k T l i c else linear k Every (record k Every (fun _ ↦ false)) i c

theorem empty_record (s : Ks) : record k Every (fun _ ↦ false) = record k Every s := by
  funext i
  exact False.elim (Finset.mem_compl.mp i.property (Finset.mem_univ _))

theorem subtract (s : Ks) :
    C s - upperPart k T s = binaryEmbed s ᵥ* rows k T (record k T s) := by
  funext c
  rw [Pi.sub_apply,LabelledBlock.phase,Pi.add_apply,upper,upper]
  by_cases h : keep k c
  · have he : (fun i ↦ rows k T (record k T s) i c) =
        fun i ↦ linear k T (record k T s) i c := by
      funext i
      simp [rows,h]
    rw [ite_eq_left h,ite_eq_left h,vecMul,he]
    change _ = (binaryEmbed s ᵥ* linear k T (record k T s)) c
    rw [linear_body]
    abel
  have he : (fun i ↦ rows k T (record k T s) i c) =
      fun i ↦ linear k Every (record k Every s) i c := by
    funext i
    simp [rows,h,empty_record k s]
  rw [ite_eq_right h,ite_eq_right h,vecMul,he]
  change _ = (binaryEmbed s ᵥ* linear k Every (record k Every s)) c
  rw [linear_body,add_zero,sub_zero]

end

/-! ## Evaluating a mask test at the fixed response -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

local notation "Pos" => Fin (dimension k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "C" => phase k Finset.univ
variable (D : ViewObserver k)

noncomputable def conditional (p : Pos) (s : Ks) (v y : Y) (u : Mask → ℝ) :=
  expectation Noise (fun e ↦ 𝔼 A, u (A + NativeFixedBody.patch k p
    (y-(binaryEmbed s ᵥ* A + v + e))))

noncomputable def measure (p : Pos) (s : Ks) (y : Y) :=
  conditional k p s (C s) y

theorem measured (p : Pos) (s : Ks) (y : Y) :
    |measure k p s y (centered k D y)| =
      charge k p D C (fun _ ↦ Equiv.refl _) y s := by
  rw [charge,Equiv.refl_apply,add_sub_cancel_right,NativeSketch.residual_eq]
  rfl

theorem affine (p : Pos) (s : Ks) (b x : Y) :
    measure k p s (b+upperPart k T s) (centered k D x) =
      residual k p D s (binaryEmbed s ᵥ* rows k T (record k T s)) b x := by
  rw [← subtract,NativeSketch.residual_eq]
  unfold measure conditional
  apply congrArg (expectation Noise)
  funext e
  have h (A : Mask) :
      b + upperPart k T s - (binaryEmbed s ᵥ* A + C s + e) =
        b - (binaryEmbed s ᵥ* A + (C s - upperPart k T s) + e) := by abel
  simp only [h]

theorem sum (p : Pos) (s : Ks) (b : Y) {I : Type} [Fintype I] (u : I → Mask → ℝ) :
    measure k p s b (∑ i, u i) = ∑ i, measure k p s b (u i) := by
  simp only [measure,conditional,expectation,Finset.sum_apply,Finset.expect_sum_comm,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem factor (p : Pos) (s : Ks) (b : Y) (w : ℝ) (u : Mask → ℝ) :
    measure k p s b (w • u) = w * measure k p s b u := by
  simp only [measure,conditional,expectation,Pi.smul_apply,smul_eq_mul,← Finset.mul_expect,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.CommonPhase
