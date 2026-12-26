import FormalProof4FHE.LWE.GSWOneCircularNativePatchStored

/-! # Separating the low diagonal mask bits in a selected block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePivot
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

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativePatch (patch put)
open NativeOrientation (pivot select)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Writing and toggling the low bit of a native mask word -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "W" => width k

def low (x : Q) := decide (x.val % 2 = 1)

def write (x : Q) (b : Bool) : Q := ↑(2 * (x.val / 2) + b.toNat)

def swap (x : Q) := write k x (!(low k x))

theorem val_write (x : Q) (b : Bool) :
    (write k x b).val = 2 * (x.val / 2) + b.toNat := by
  have hx := x.val_lt
  obtain ⟨l,hl⟩ := NativeOrientation.modulus_even k
  apply ZMod.val_natCast_of_lt
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem low_write (x : Q) (b : Bool) : low k (write k x b) = b := by
  rw [low,val_write]
  cases b <;> simp

theorem write_twice (x : Q) (a b : Bool) : write k (write k x a) b = write k x b := by
  apply ZMod.val_injective
  rw [val_write,val_write,val_write]
  cases a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem write_low (x : Q) : write k x (low k x) = x := by
  apply ZMod.val_injective
  rw [val_write,low]
  by_cases h : x.val % 2 = 1 <;> simp [h] <;> omega

theorem low_swap (x : Q) : low k (swap k x) = !(low k x) := low_write _ _ _

theorem swap_twice (x : Q) : swap k (swap k x) = x := by
  rw [swap,low_swap,Bool.not_not,swap,write_twice,write_low]

theorem write_swap (x : Q) : write k (swap k x) false = write k x false := write_twice _ _ _ _

theorem swap_bound (x : Q) : (LatticeCrypto.centeredRepr (x - swap k x)).natAbs ≤ 1 := by
  have he : x - swap k x = (((x.val:ℤ) - (swap k x).val:ℤ):Q) := by simp
  rw [he]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  rw [swap,val_write]
  cases low k x <;> simp <;> omega

theorem high_fixed (x : Q) (i : Fin W) (hi : i.val ≠ 0) :
    (word W (write k x false)).getLsbD i = (word W x).getLsbD i := by
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,Bool.true_and]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [ha,← Nat.testBit_div_two,← Nat.testBit_div_two,val_write,Bool.toNat_false,add_zero,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem bottom_zero (x : Q) :
    (word W (write k x false)).getLsbD 0 = false := by
  simp [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq,val_write]

end

/-! ## The selected low bits of diagonal mask words -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "lvl" => Fin Wg
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Masks" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))

local notation "Pos" => Fin (dimension k)
local notation "pin" => NativeOrientation.pivot k

def revise (A : Cells) (f : Pos → Q → Q) (X : Masks) : Masks :=
  fun i c ↦ if i ∈ A ∧ c = pin i then f i (X i c) else X i c

def turn (A : Cells) (w : Ks) (X : Masks) : Masks :=
  revise k A (fun i x ↦ if w i then swap k x else x) X

def erase (A : Cells) (X : Masks) : Masks :=
  revise k A (fun _ x ↦ write k x false) X

def flags (A : Cells) (X : Masks) : Ks := fun i ↦ if i ∈ A then low k (X i (pin i)) else false

theorem turn_twice (A : Cells) (w : Ks) : Function.Involutive (turn k A w) := by
  intro X
  ext i c
  simp only [turn,revise]
  split_ifs <;> simp [swap_twice]

theorem erase_turn (A : Cells) (w : Ks) (X : Masks) :
    erase k A (turn k A w X) = erase k A X := by
  ext i c
  simp only [erase,turn,revise]
  split_ifs <;> simp [write_swap]

theorem erase_twice (A : Cells) (X : Masks) : erase k A (erase k A X) = erase k A X := by
  ext i c
  simp only [erase,revise]
  split <;> simp [write_twice]

theorem restore (A : Cells) (X : Masks) :
    turn k A (flags k A X) (erase k A X) = X := by
  ext i c
  simp only [turn,erase,revise]
  split
  next h =>
    obtain ⟨hi,rfl⟩ := h
    simp only [flags,ite_eq_left hi]
    have he := write_low k (X i (pin i))
    cases hx : low k (X i (pin i)) <;> simp [swap,low_write,write_twice,hx] at he ⊢ <;> exact he
  · rfl

theorem pivot_inj : Function.Injective (pin) := by
  intro i j h
  let l : lvl := ⟨0,by simp [native,scale]⟩
  have he : NativePad.field k (levelRow k (i,i.succ) l) =
      NativePad.field k (levelRow k (j,j.succ) l) := congrArg (NativePad.field k) h
  rw [NativePad.field_level,NativePad.field_level] at he
  exact (Prod.mk.inj (Option.some.inj he)).1

theorem patch_pivot (A : Cells) (v : V) (i : Pos) :
    (patch k A v).1 i (pin i) = 0 := by
  let l : lvl := ⟨0,by simp [native,scale]⟩
  change put k A v (levelRow k (i,i.succ) l) i = 0
  rw [NativePatch.mask_slot]
  simp

theorem patch_same (A : Cells) (x y : Ks) (h : ∀ i ∈ A, x i = y i) :
    patch k A (binaryEmbed x) = patch k A (binaryEmbed y) := by
  refine Prod.ext ?_ rfl
  ext i c
  change put k A (binaryEmbed x) c i = put k A (binaryEmbed y) c i
  apply NativePad.columns k (P := fun a ↦ put k A (binaryEmbed x) a i =
    put k A (binaryEmbed y) a i) _ _ c
  · intro j
    simp [NativePatch.public_slot]
  intro j u l
  cases u using Fin.cases with
  | zero => simp [NativePatch.body_slot]
  | succ r =>
    rw [NativePatch.mask_slot,NativePatch.mask_slot]
    split
    next h' => simp only [binaryEmbed,h j h'.1]
    · rfl

theorem flags_turn (A : Cells) (w : Ks) (X : Masks) (i : Pos) (hi : i ∈ A) :
    flags k A (turn k A w X) i = NativeUnit.switch k (flags k A X) w i := by
  cases hw : w i <;> simp [flags,turn,revise,NativeUnit.switch,hi,hw,low_swap]

end

/-! ## A deterministic representation with one bit withheld per selected control -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Cells" => Finset (Fin (dimension k))

def clear (A : Cells) (X : Obs) : Obs := (erase k A X.1,X.2)

def change (A : Cells) (w : Ks) (X : Obs) : Obs := (turn k A w X.1,X.2)

def shift (A : Cells) (z : Ks) := patch k A (binaryEmbed z)

def normal (A : Cells) (X : Obs) : Obs :=
  clear k A X + shift k A (flags k A X.1)

def refill (A : Cells) (z : Ks) (Y : Obs) : Obs := change k A z (Y - shift k A z)

theorem recover (A : Cells) (X : Obs) : refill k A (flags k A X.1) (normal k A X) = X := by
  rw [refill,normal,add_sub_cancel_right]
  exact Prod.ext (restore k A X.1) rfl

theorem only_selected (A : Cells) (X : Obs) (z : Ks) (h : ∀ i ∈ A, z i = flags k A X.1 i) :
    refill k A z (normal k A X) = X := by
  rw [refill,normal,shift,shift,patch_same k A z _ h,add_sub_cancel_right]
  refine Prod.ext ?_ rfl
  have ht : turn k A z (erase k A X.1) = turn k A (flags k A X.1) (erase k A X.1) := by
    ext i c
    unfold turn revise
    split
    next hc => simp only [h i hc.1]
    · rfl
  exact ht.trans (restore k A X.1)

theorem change_twice (A : Cells) (w : Ks) : Function.Involutive (change k A w) :=
  fun X ↦ Prod.ext (turn_twice k A w X.1) rfl

theorem clear_shift (A : Cells) (z : Ks) (X : Obs) :
    clear k A (X + shift k A z) = clear k A X + shift k A z := by
  refine Prod.ext ?_ rfl
  ext i c
  simp only [clear,erase,revise,Prod.fst_add,Matrix.add_apply]
  split
  next h =>
    rw [h.2,shift,patch_pivot,add_zero,add_zero]
  · rfl

theorem normal_change (A : Cells) (w : Ks) (X : Obs) :
    normal k A (change k A w X) =
      clear k A (X + shift k A (NativeUnit.switch k (flags k A X.1) w)) := by
  have he : clear k A (change k A w X) = clear k A X := Prod.ext (erase_turn _ _ _ _) rfl
  rw [normal,he,clear_shift]
  exact congrArg (_+·) (patch_same k A _ _ (flags_turn k A w X.1))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePivot
