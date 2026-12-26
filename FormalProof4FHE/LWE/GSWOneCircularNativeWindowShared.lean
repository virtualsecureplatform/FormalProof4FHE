import FormalProof4FHE.LWE.GSWOneCircularNativeWindowCells

/-! # Normalization preserves the mask digits and response words that parties share -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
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
open NativeRows (chosen chosen_card put outside insertRows insert_outside publicMask)
open NativeBlock (Apart)
open NativeMoment (integrate_sign image_covers)
open NativeSparse (Random)
open NativeLevel (Fit)
open NativeCube (Enough)
open LeftoverHash (binarySubsetSum)

/-! ## Preservation of the common mask digits and responses -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Q" => ZMod (modulus k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "q" => modulus k

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))

local notation "p₀" => modulus (atRoot k)
open NativePivot (place write)
open NativeOrientation (act select)
open NativeDisclosure (post localMap)
open Parity (combine)

def Shared (I : Cells) (X X' : Obs) :=
  publicMask k I X.1 = publicMask k I X'.1 ∧ X.2 = X'.2

def Wide (i : ℕ) := modulus (atRoot i) * 2 ∣ modulus i

theorem wide : ∀ᶠ i in atTop, Wide i := by
  filter_upwards [eventually_ge_atTop 64] with i hi
  have hu : atRoot i < i := by
    unfold atRoot
    have h := Nat.le_sqrt.mp (le_refl (Nat.sqrt i))
    nlinarith [sq_nonneg ((Nat.sqrt i : ℤ) - 2)]
  have hv : width (atRoot i) < width i := by
    unfold width scale
    nlinarith
  unfold Wide
  rw [show modulus (atRoot i) = 2^width (atRoot i) by unfold modulus; rfl,
    show modulus i = 2^width i by unfold modulus; rfl,← pow_succ]
  exact pow_dvd_pow _ hv

theorem parity (hw : Wide k) (x y : Q) (h : (p₀:Q)*x = (p₀:Q)*y) : x.val % 2 = y.val % 2 := by
  have hh : p₀*x.val ≡ p₀*y.val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact h
  exact Nat.ModEq.mul_left_cancel' (by unfold modulus; positivity : p₀ ≠ 0) (hh.of_dvd hw)

theorem write_eq (x : Q) (b : Bool) :
    write k x b = x - (↑(x.val % 2) : Q) + b.toNat := by
  have h : x = ((2*(x.val / 2) + x.val%2:ℕ):Q) := by
    rw [show 2*(x.val / 2) + x.val%2 = x.val by omega,ZMod.natCast_zmod_val]
  conv_rhs => lhs; lhs; rw [h]
  rw [write,Nat.cast_add,Nat.cast_add,add_sub_cancel_right]

theorem place_shared (hw : Wide k) (I : Cells) (X X' : Obs) (h : Shared k I X X') (b : Ks) :
    Shared k I (place k allBits b X) (place k allBits b X') := by
  refine ⟨?_,h.2⟩
  ext i j
  have he := congrFun (congrFun h.1 i) j
  simp only [publicMask,Matrix.of_apply] at he
  simp only [publicMask,Matrix.of_apply,NativePivot.place_word,Finset.mem_univ,true_and]
  by_cases hi : i ∈ I
  · simp only [hi,ite_true] at he ⊢
    split
    · rw [write_eq,write_eq,mul_add,mul_add,mul_sub,mul_sub,he,parity k hw _ _ he]
    · exact he
  simp only [hi,ite_false] at he ⊢
  rw [he]

end

/-! ## Normalization respects the shared view -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Cells" => Finset (Fin (dimension k))

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))

local notation "MapX" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "base" => NativeOrientation.normal k
open NativePivot (place write)
open NativeOrientation (act select)
open NativeDisclosure (post localMap)
open Parity (combine)

open Tangent.Clique.Direct.Complement (negateRows flipRaw indicator)
open Tangent.Clique.Direct.Flip (reflect)
open NativeBias (pattern)

theorem act_shared (I : Cells) (X X' : Obs) (h : Shared k I X X') (b : Ks) :
    Shared k I (act k b X) (act k b X') := by
  refine ⟨?_,?_⟩
  · rw [act,act,flipRaw,flipRaw,Prod.fst_add,Prod.fst_add,NativeRows.mask_add,NativeRows.mask_add]
    refine congrArg (· + _) ?_
    ext i j
    have he := congrFun (congrFun h.1 i) j
    simp only [publicMask,Matrix.of_apply] at he
    simp only [publicMask,Matrix.of_apply,negateRows,reflect]
    split <;> rename_i hi <;> simp only [hi,ite_true,ite_false] at he ⊢ <;>
      split <;> simp only [mul_neg,he]
  simp only [act,flipRaw,negateRows,Prod.snd_add,h.2]

def prepare (b : Ks) (X : Obs) := base (place k allBits b X)

theorem prepare_shared (hw : Wide k) (I : Cells) (X X' : Obs) (h : Shared k I X X') (b : Ks) :
    Shared k I (prepare k b X) (prepare k b X') := by
  simp only [prepare,NativeOrientation.normal,NativeDisclosure.select_place]
  exact act_shared k I _ _ (place_shared k hw I X X' h b) b

theorem prepare_local (hw : Wide k) (b : Ks) (Y : MapX) (hy : NativeRows.Local k Y) :
    NativeRows.Local k (fun T z ↦ prepare k b (Y T z)) := by
  intro I T T' z he
  exact prepare_shared k hw I _ _ (hy I T T' z he) b

theorem post_score (b : Ks) (d : offer) (X : Obs) :
    post k b d (save X) = d (save (prepare k b X)) := by
  simp only [NativeDisclosure.post,NativeDisclosure.force,NativeOrientation.unpacked,prepare,
    IntervalCover.Circuit.Gates.Decode.unpack,readView_storeTranscript]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
