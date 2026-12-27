import FormalProof4FHE.LWE.GSWOneCircularShortOrbitPairs

/-! # A fixed pair of public mask bits characterizes circular security -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShortOrbit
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

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

/-! ## An exact criterion using three fixed mask patterns -/

section

local notation "Vec" k:arg => Bits (dimension k)
local notation "emptyAt" k:arg => (fun _ : Fin (dimension k) ↦ false)

variable (x y : ∀ i, Vec i)

def Distinct :=
  ∀ i, emptyAt i ≠ x i ∧ emptyAt i ≠ y i ∧ x i ≠ y i

def SmallValue (V : Views) :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal |value i (V i) (D i) (x i) (y i)|)

theorem paired {Z : Marks} (h : NativeConditional.Secure Z)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      (gap i (Z i) (jointly (read i (D i) (x i)) (read i (D i) (y i))))) := by
  refine h (queryPoly P + queryPoly P + 1) _ fun i ↦ ?_
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact jointly_size (read_size i _ _ (hd i) _) (read_size i _ _ (hd i) _)

theorem of_hidden {Z : Marks} (h : NativeConditional.Secure Z) (hs : Distinct x y) :
    SmallValue x y (fun i ↦ actual i (Z i)) := by
  intro P D hd
  have hn := paired x y h P D hd
  have hx := paired (fun i ↦ emptyAt i) x h P D hd
  have hy := paired (fun i ↦ emptyAt i) y h P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hx hy) hn)
  intro i
  exact ENNReal.ofReal_le_ofReal (bound i _ _ _ _ (hs i).1 (hs i).2.1 (hs i).2.2)

theorem ordinary (hl : Hard dimension) (hs : Distinct x y) :
    SmallValue x y (fun i ↦ actual i 0) :=
  of_hidden x y (NativeConditional.zero_secure hl) hs

theorem circular (hl : Hard dimension) (h : SmallValue x y key) : Circular := by
  apply (NativeHalf.circular_iff_first hl).mpr
  intro P D hd
  let T := fun i ↦ NativeHalf.flip i (NativePublic.first i) (D i)
  have ht : Small T (queryPoly P) := fun i ↦ NativeShift.shifted_gates i P _ (hd i) _
  have hinv (Q : Polynomial ℕ) (F : ∀ i, ViewObserver i) (hf : Small F Q) :=
    h (Q+1) (fun i ↦ invert i (F i)) (fun i ↦ invert_size i Q _ (hf i))
  have hb := negligible_ofReal_add (negligible_ofReal_add (h P D hd) (hinv P D hd))
    (negligible_ofReal_add (h _ T ht) (hinv _ T ht))
  refine negligible_of_le ?_ hb
  intro i
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (finite i (D i) (x i) (y i)))
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)

theorem circular_iff (hl : Hard dimension) (hs : Distinct x y) :
    Circular ↔ SmallValue x y key :=
  ⟨fun h ↦ of_hidden x y ((NativeConditional.circular_iff hl).mp h) hs,circular x y hl⟩

end

/-! ## The first two rows of the first public mask -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)

local notation "a₀" => publicColumn (native k) (n := dimension k)
  (p := publicSamples k) (NativePublic.first k)
local notation "hi" => ((modulus k / 2 : ℕ) : ZMod (modulus k))
local notation "Obs" => HelperEntropy.Observation k

local notation "emptyMask" => (fun _ : Fin (dimension k) ↦ false)

local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

def single (i : Fin N) : Ks := fun j ↦ decide (j = i)

theorem active (i : Fin N) : emptyMask ≠ single k i := by
  intro h
  simpa [single] using congrFun h i

theorem distinct {i j : Fin N} (hne : i ≠ j) : single k i ≠ single k j := by
  intro h
  simpa [single,hne] using congrFun h i

theorem one_sign (s : Ks) (i : Fin N) :
    sign s (single k i) = if s i then -1 else 1 := by
  unfold Parity.walsh
  rw [Finset.prod_eq_single i]
  · cases s i <;> simp [single,Parity.bitSign]
  · exact fun j _ h ↦ by simp [single,h,Parity.bitSign]
  simp

theorem original (D : offer) (X : Obs) : read k D emptyMask (save X) = D (save X) := by
  have h : adjust k emptyMask false = 0 := by
    apply Prod.ext
    · ext i c
      rw [SelectedMask.mask]
      simp
    exact SelectedMask.adjustment k _
  simp only [read,applyBit,NativeShift.shifted,unpack,readView_storeTranscript,h,add_zero]

theorem one_mask (i j : Fin N) (c : Fin (count k)) :
    (adjust k (single k i) false).1 j c = if j = i ∧ c = a₀ then hi else 0 := by
  rw [SelectedMask.mask]
  simp [single]

theorem room : 2 ≤ N := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  exact Nat.le_mul_of_pos_right _ (by positivity)

def left := single k ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (room k)⟩

def right := single k ⟨1,room k⟩

end

theorem two_rows : Distinct left right := by
  intro i
  exact ⟨active i _,active i _,distinct i (fun h ↦ by
    have ht := congrArg Fin.val h
    exact absurd ht (by decide : (0:ℕ) ≠ 1))⟩

theorem criterion (hl : Hard dimension) :
    Circular ↔ SmallValue left right key := circular_iff left right hl two_rows

theorem zero_key (hl : Hard dimension) :
    SmallValue left right (fun i ↦ actual i 0) := ordinary left right hl two_rows

end FormalProof4FHE.LWE.GSWOneCircular.ShortOrbit
