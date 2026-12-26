import FormalProof4FHE.LWE.GSWOneCircularNativeHintsGap

/-! # A reference word for each unordered pair of reserved bits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "M" => count k
local notation "W" => width k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Ks" => Bits (dimension k)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)
local notation "pub" => publicSamples k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index Products LinearPart
  product levelRow gadgetBlock signal_product at_level at_public message replaceMessage)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Y" => Fin (count k) → ZMod (modulus k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k

open GSWQuadraticPreimageGSW
local notation "anchorScale" => (2 : ZMod (modulus k)) ^ (width k - cutoff k)

def baseLevel : Fin Wg :=
  ⟨cutoff k,by
    change cutoff k < width k
    unfold cutoff width scale
    have : 0 < (k+1)^2 := by positivity
    omega⟩

def reference (i j : Fin N) : Fin M :=
  levelRow k (min i j,(max i j).succ) (baseLevel k)

theorem reference_eq (T : Finset (Fin N)) (s : Ks) (i j : Fin N)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    upperPart k T s (reference k i j) =
      if s i = true ∧ s j = true then -stepSize else 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · unfold reference
    rw [min_eq_left h.le,max_eq_right h.le,upper_pair k T s _ _ _ hi hj hne]
    simp [baseLevel]
  unfold reference
  rw [min_eq_right h.le,max_eq_left h.le,upper_pair k T s _ _ _ hj hi hne.symm]
  simp [baseLevel,and_comm]

theorem upper_ratio (T : Finset (Fin N)) (s : Ks) (i j : Fin N) (d : Fin Wg)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) (hd : cutoff k ≤ d.val) :
    upperPart k T s (levelRow k (i,j.succ) d) =
      (2:R)^(d.val-cutoff k) * upperPart k T s (reference k i j) := by
  rw [upper_pair k T s i j d hi hj hne,reference_eq k T s i j hi hj hne]
  simp only [hd,true_and]
  split
  · rw [mul_neg,← pow_add,Nat.sub_add_cancel hd]
  rw [mul_zero]

theorem scale_zero : anchorScale * stepSize = 0 := by
  have h : cutoff k ≤ W := Nat.sub_le _ _
  rw [← pow_add,Nat.sub_add_cancel h]
  have e : (2:R)^W = ↑(modulus k) := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
    exact congrArg (Nat.cast : ℕ → R) (show 2^W = modulus k by unfold modulus; rfl)
  rw [e,ZMod.natCast_self]

theorem upper_scaled (T : Finset (Fin N)) (s : Ks) (c : Fin M) :
    anchorScale * upperPart k T s c = 0 := by
  rw [upper_apply,mul_neg,← mul_assoc,scale_zero,zero_mul,neg_zero]

/-! ## Keeping the low part of one reference and every relative word -/

abbrev Address := Fin N × Fin N × Fin Wg

def address (c : Fin M) : Option (Address k) :=
  Fin.addCases (fun _ ↦ none) (fun u ↦
    let a := selfKeyPosition N Wg u
    Fin.cases none (fun j ↦ some (a.1,j,a.2.2)) a.2.1) c

theorem address_public (i : Fin pub) : address k (row i) = none := by
  simp [address,publicColumn,count,errorCount]

theorem address_body (i : Fin N) (d : Fin Wg) :
    address k (levelRow k (i,0) d) = none := by
  simp [address,levelRow,count,errorCount,selfKeyPosition_selfKeyColumn]

theorem address_pair (i j : Fin N) (d : Fin Wg) :
    address k (levelRow k (i,j.succ) d) = some (i,j,d) := by
  simp [address,levelRow,count,errorCount,selfKeyPosition_selfKeyColumn]

def relevant (T : Finset (Fin N)) (a : Address k) : Prop :=
  a.1 ∈ T ∧ a.2.1 ∈ T ∧ a.1 ≠ a.2.1 ∧ cutoff k ≤ a.2.2.val

instance (T : Finset (Fin N)) (a : Address k) : Decidable (relevant k T a) := by
  unfold relevant
  infer_instance

/-- Apply a fixed linear transformation to bodies only. At the first high level of
each internal unordered pair we retain the low bits, shifted to the top of the word.
All other affected words are differences with multiples of that reference. -/
def expose (T : Finset (Fin N)) (b : Y) : Y := fun c ↦
  match address k c with
  | none => b c
  | some a =>
    if relevant k T a then
      let r := reference k a.1 a.2.1
      if c = r then anchorScale * b c
      else b c - (2:R)^(a.2.2.val - cutoff k) * b r
    else b c

theorem expose_public (T : Finset (Fin N)) (b : Y) (i : Fin pub) :
    expose k T b (row i) = b (row i) := by
  rw [expose,address_public]

theorem expose_body (T : Finset (Fin N)) (b : Y) (i : Fin N) (d : Fin Wg) :
    expose k T b (levelRow k (i,0) d) = b (levelRow k (i,0) d) := by
  unfold expose
  rw [address_body]

theorem expose_other (T : Finset (Fin N)) (b : Y) (i j : Fin N) (d : Fin Wg)
    (h : ¬relevant k T (i,j,d)) :
    expose k T b (levelRow k (i,j.succ) d) = b (levelRow k (i,j.succ) d) := by
  simp only [expose,address_pair,ite_eq_right h]

theorem expose_word (T : Finset (Fin N)) (c : Fin M) :
    ∃ (r : Fin M) (z : R), ∀ b, expose k T b c = b c + z * b r := by
  unfold expose
  cases address k c with
  | none => exact ⟨c,0,fun _ ↦ by simp⟩
  | some a =>
    by_cases ha : relevant k T a
    · simp only [ite_eq_left ha]
      split
      · exact ⟨c,anchorScale - 1,fun _ ↦ by ring⟩
      exact ⟨reference k a.1 a.2.1,-(2:R)^(a.2.2.val - cutoff k),fun _ ↦ by ring⟩
    exact ⟨c,0,fun _ ↦ by simp [ha]⟩

/-! ## The public transformation removes every remaining internal shift -/

theorem expose_add (T : Finset (Fin N)) (b c : Y) :
    expose k T (b+c) = expose k T b + expose k T c := by
  funext j
  obtain ⟨r,z,h⟩ := expose_word k T j
  simp only [Pi.add_apply,h]
  ring

theorem expose_anchor (T : Finset (Fin N)) (b : Y) (i j : Fin N)
    (hi : i ∈ T) (hj : j ∈ T) (hlt : i < j) :
    expose k T b (reference k i j) = anchorScale * b (reference k i j) := by
  have h : relevant k T (i,j,baseLevel k) :=
    ⟨hi,hj,hlt.ne,le_rfl⟩
  unfold expose
  simp only [reference,min_eq_left hlt.le,max_eq_right hlt.le,address_pair,ite_eq_left h]
  split
  · rfl
  · exact False.elim (by apply ‹¬_›; rfl)

theorem cancel_pair (T : Finset (Fin N)) (s : Ks) (i j : Fin N) (d : Fin Wg) :
    expose k T (upperPart k T s) (levelRow k (i,j.succ) d) = 0 := by
  by_cases h : relevant k T (i,j,d)
  · obtain ⟨hi,hj,hne,hd⟩ := h
    have ht : relevant k T (i,j,d) := ⟨hi,hj,hne,hd⟩
    unfold expose
    rw [address_pair]
    simp only [ite_eq_left ht]
    split
    · exact upper_scaled k T s _
    rw [upper_ratio k T s i j d hi hj hne hd,sub_self]
  rw [expose_other k T _ i j d h]
  by_cases h' : internal k T (i,j.succ)
  · simp only [internal,Fin.cases_succ] at h'
    have hd : ¬cutoff k ≤ d.val := fun hd ↦ h ⟨h'.1,h'.2.1,h'.2.2,hd⟩
    rw [upper_pair k T s i j d h'.1 h'.2.1 h'.2.2]
    simp [hd]
  exact upper_elsewhere k T s _ d h'

theorem cancel_upper (T : Finset (Fin N)) (s : Ks) :
    expose k T (upperPart k T s) = 0 := by
  funext c
  unfold count errorCount at c
  refine Fin.addCases (fun a ↦ ?_) (fun u ↦ ?_) c
  · exact (expose_public k T _ a).trans (upper_public k T s a)
  have ha (i : Fin N) (j : Fin (N+1)) (d : Fin Wg) :
      expose k T (upperPart k T s) (levelRow k (i,j) d) = 0 := by
    cases j using Fin.cases with
    | zero =>
      rw [expose_body]
      exact upper_elsewhere k T s _ d (by simp [internal])
    | succ j => exact cancel_pair k T s i j d
  let a := selfKeyPosition N Wg u
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = u := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  have hz := ha a.1 a.2.1 a.2.2
  rw [levelRow,he] at hz
  exact hz

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
