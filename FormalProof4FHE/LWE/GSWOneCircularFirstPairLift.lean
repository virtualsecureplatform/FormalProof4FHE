import FormalProof4FHE.LWE.GSWOneCircularPairedShiftSecurity
import FormalProof4FHE.LWE.GSWOneCircularTableShiftAction

/-! # The first table increment in the gadget compiler -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstPair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeHints (address address_public address_body address_pair)
open NativeTriangle (down raiseBatch correction)
open IntervalTriangle (Table)

/-! ## An exact public change on a single short-table response -/

section
variable (k : ℕ)
local notation "q" => modulus k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "R" => ZMod (modulus k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "upper" => BatchTranscript (ZMod (modulus k)) (aux k) (Nat.choose (aux k) 2)
local notation "wide" => ZMod (modulus (FreeSet.index k))

def spike (c : ix) : Table k := (0,Pi.single c ((2:wide)^b))

def raised (c : ix) : upper := (0,Pi.single c ((2:R)^a))

theorem no_low (c : ix) : down v (spike k c) = 0 := by
  have he : spike k c = ((2:wide)^b) • ((0,Pi.single c 1) : Table k) := by
    ext i j
    · simp [spike]
    by_cases hh : i = c <;> simp [spike,hh,Pi.single_eq_of_ne]
  rw [he]
  exact TableShift.multiple (IntervalTriangle.small_split k) b
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) _

theorem raise (c : ix) : raiseBatch q l (spike k c) = raised k c := by
  apply Prod.ext
  · ext i j
    simp [raiseBatch,NativeResize.merge,HelperEntropy.join,spike,raised]
  funext z
  by_cases he : z = c
  · subst z
    simp only [raiseBatch,NativeResize.merge,spike,raised,Prod.snd_zero,Pi.zero_apply,
      ZMod.val_zero,Nat.cast_zero,zero_add,Pi.single_eq_same]
    change HelperEntropy.high (IntervalTriangle.lift k) ((2:wide)^b) = (2:R)^a
    rw [← show ((2^b:ℕ) : wide) = (2:wide)^b by simp,NativeTriangle.high_nat,
      ← IntervalTriangle.factor]
    simp
  simp [raiseBatch,NativeResize.merge,spike,raised,he]

theorem slot {n : ℕ} {i j x y : Fin n} (hij : i < j) (hxy : x ≠ y) :
    Triangle.slot x y hxy = Triangle.rank i j hij ↔ x = i ∧ y = j ∨ x = j ∧ y = i := by
  rcases lt_or_gt_of_ne hxy with hx|hx
  · have he : Triangle.slot x y hxy = Triangle.rank x y hx := by
      unfold Triangle.slot
      simp [min_eq_left hx.le,max_eq_right hx.le]
    rw [he]
    constructor
    · exact fun ht ↦ Or.inl (Triangle.unique hx hij ht)
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    omega
  have he : Triangle.slot x y hxy = Triangle.rank y x hx := by
    unfold Triangle.slot
    simp [min_eq_right hx.le,max_eq_left hx.le]
  rw [he]
  constructor
  · intro ht
    obtain ⟨hy,hx⟩ := Triangle.unique hx hij ht
    exact Or.inr ⟨hx,hy⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · omega
  rfl

end

/-! ## Only the two orientations of the selected pair change -/

section
variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "I" => Fin (dimension k)
local notation "D" => Fin (aux k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)
local notation "atPos" => Core.builder e
local notation "top" => (2 : ZMod (modulus k))^(width k - width (FreeSet.index k)/3)

def Hits (i j x y : I) : Prop := x = i ∧ y = j ∨ x = j ∧ y = i

theorem ordered {i j : I} (hij : i < j) (x y : I) :
    PairedShift.order k x y = (i,j) ↔ Hits k i j x y := by
  rcases le_total x y with hh|hh
  · simp [PairedShift.order,hh,Hits]; omega
  simp [PairedShift.order,hh,Hits]; omega

theorem lookup {i j : D} (hij : i < j) (x y : D) :
    Triangle.read (raised k (Triangle.rank i j hij)) x y =
      ((0 : D → R),if x = i ∧ y = j ∨ x = j ∧ y = i then top else 0) := by
  by_cases hh : x = y
  · have he : ¬(x = i ∧ y = j ∨ x = j ∧ y = i) := by omega
    rw [Triangle.read,dite_eq_right (not_not.mpr hh),ite_eq_right he]
    rfl
  apply Prod.ext
  · funext z; simp [Triangle.read,hh,raised]
  rw [Triangle.read,dite_eq_left hh,raised]
  by_cases hc : x = i ∧ y = j ∨ x = j ∧ y = i
  · simp [hc,(slot hij hh).mpr hc]
  simp [hc,Pi.single_eq_of_ne (mt (slot hij hh).mp hc)]

theorem builder {i j : D} (hij : i < j) (x y : I) :
    atPos (raised k (Triangle.rank i j hij)) 0 x y =
      ((0 : I → R),if Hits k (inc i) (inc j) x y then top else 0) := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  cases x with
  | inr x =>
    simp [Core.builder,Hits]
    rfl
  | inl x =>
    cases y with
    | inr y =>
      simp [Core.builder,Hits]
      rfl
    | inl y =>
      simp only [Core.builder,Equiv.symm_apply_apply,lookup k hij,Core.raiseTerm]
      refine Prod.ext ?_ ?_
      · funext z
        obtain ⟨z,rfl⟩ := e.surjective z
        cases z <;> simp [Restriction.join]
      simp [Hits]

end

/-! ## How the public increment scales at each stored gadget level -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "R" => ZMod (modulus k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "D" => Fin (aux k)
local notation "Col" => Fin (count k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "upper" => BatchTranscript (ZMod (modulus k)) (aux k) (Nat.choose (aux k) 2)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)
local notation "top" => (2 : ZMod (modulus k))^(width k - width (FreeSet.index k)/3)

noncomputable def clip (i j : I) : Y := fun c ↦
  match address k c with
  | none => 0
  | some (x,y,t) => if Hits k i j x y ∧ a ≤ t.val then (2:R)^t.val else 0

theorem expand (P : Prop) [Decidable P] (t : ℕ) :
    Product.amplify a t ((0,if P then top else 0) : Product.Term q N) =
      ((0 : I → R),if P ∧ a ≤ t then (2:R)^t else 0) := by
  by_cases ht : t < a
  · simp [Product.amplify,ht,not_le.mpr ht]
    rfl
  simp only [Product.amplify,ite_eq_right ht,not_lt.mp ht,and_true,smul_zero]
  split
  · rw [← pow_add,Nat.sub_add_cancel (not_lt.mp ht)]
  rw [mul_zero]

theorem control (X : upper) (x y : I) (t : Level) :
    Core.term e X a g pub (levelRow k (x,y.succ) t) =
      if y = x then 0 else Product.amplify a t.val (Core.builder e X 0 x y) := by
  simp [Core.term,Product.term,levelRow,Product.control,fullLayout,selfKeyLayout,
    encryptedIndex,selfKeyPosition_selfKeyColumn]

theorem term {i j : D} (hij : i < j) (c : Col) :
    Core.term e (raised k (Triangle.rank i j hij)) a g pub c =
      (0,clip k (inc i) (inc j) c) := by
  have hn : inc i ≠ inc j := fun hh ↦ hij.ne (Sum.inl.inj (e.injective hh))
  refine NativePad.columns k (P := fun u' ↦
    Core.term e (raised k (Triangle.rank i j hij)) a g pub u' =
      (0,clip k (inc i) (inc j) u')) ?_ ?_ c
  · intro x
    rw [clip,address_public]
    simp [Core.term,Product.term,publicColumn]
    rfl
  intro x y t
  cases y using Fin.cases with
  | zero =>
    erw [clip,address_body]
    simp [Core.term,Product.term,levelRow,Product.control,fullLayout,selfKeyLayout,
      selfKeyPosition_selfKeyColumn]
    rfl
  | succ y =>
    erw [control,clip,address_pair]
    by_cases hy : y = x
    · have ht : ¬Hits k (inc i) (inc j) x y := by
        unfold Hits
        rintro (⟨hx,hy'⟩|⟨hx,hy'⟩) <;> apply hn <;> grind
      rw [ite_eq_left hy]
      simp only [ht,false_and,ite_false]
      rfl
    rw [ite_eq_right hy,builder,expand]

theorem correction_eq {i j : D} (hij : i < j) :
    correction e g pub a l (spike k (Triangle.rank i j hij)) =
      (0,clip k (inc i) (inc j)) := by
  rw [NativeTriangle.correction,raise,NativeTriangle.translate]
  unfold Core.compiler
  simp only [term,Pi.zero_apply]
  refine Prod.ext ?_ rfl
  ext x y
  exact neg_zero

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstPair
