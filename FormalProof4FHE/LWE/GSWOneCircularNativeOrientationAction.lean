import FormalProof4FHE.LWE.GSWOneCircularNativeWitnessSecurity

/-! # One orientation bit per control and the normalized GSW transcript -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrientation
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section


open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
open NativeBias (pattern)
open Tangent.Clique.Direct.Complement (flipRaw negateRows indicator flag publicMap applyTo)
open GSWQuadraticPreimageGSW
open Parity (flipBy)

def pivot (i : Fin N) : Fin M :=
  Fin.natAdd pub (selfKeyColumn i i.succ ⟨0,by simp [native,scale]⟩)

def select (X : Obs) : Ks := fun i ↦ decide ((X.1 i (pivot k i)).val % 2 = 1)

def act (a : Ks) (X : Obs) := flipRaw g pub (pattern a) X

theorem modulus_even : 2 ∣ modulus k := by
  unfold modulus scale
  exact dvd_pow_self _ (by positivity)

theorem low_bit (x : R) :
    decide ((-x + 1).val % 2 = 1) = !decide (x.val % 2 = 1) := by
  have ht : 1 < modulus k := Nat.le_of_dvd (NeZero.pos _) (modulus_even k)
  have he := Nat.mod_eq_zero_of_dvd (modulus_even k)
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_mod_of_dvd _ (modulus_even k),
    Nat.mod_eq_of_lt ht]
  apply Bool.eq_iff_iff.mpr
  by_cases hz : x = 0
  · simp [hz]
  · let _ : NeZero x := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero x]
    simp
    have h := ZMod.val_lt x
    omega

theorem pivot_act (a : Ks) (X : Obs) (i : Fin N) :
    (act k a X).1 i (pivot k i) =
    if a i then -X.1 i (pivot k i) + 1 else X.1 i (pivot k i) := by
  let j := pivot k i
  change Tangent.Clique.Direct.Flip.reflect (flag g pub (pattern a) j) (X.1 i j) +
    (stamp g pub (indicator (pattern a))).1 i j = _
  cases ha : a i <;>
    simp [j,pivot,Tangent.Clique.Direct.Complement.flag,pattern,Tangent.Clique.Direct.Flip.reflect,
      stamp,maskShift,
      jointLayout,selfKeyLayout,jointMessages,selfKeyMessages,indicator,binaryEmbed,ha,
      TFHE.Gadget.Base.gadget]

theorem select_act (a : Ks) (X : Obs) :
    select k (act k a X) = Parity.combine a (select k X) := by
  funext i
  unfold select
  rw [pivot_act]
  cases ha : a i <;> simp [Parity.combine,ha,low_bit]

theorem select_wire (i : Fin N) :
    (fun X : O ↦ select k (loadView X) i) ∈ S := by
  have hw : 0 < W := by unfold width scale; positivity
  let j : Index N M W := (some i,pivot k i,⟨0,hw⟩)
  have he : (fun X : O ↦ select k (loadView X) i) = NativeShift.entry k j := by
    funext X
    change decide (_ = 1) = (word W ((loadView X).1 i (pivot k i))).getLsbD 0
    rw [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq]
    simp [hw]
  rw [he]
  exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem indicate (a : Ks) : indicator (pattern a) = a := by
  funext i
  simp [indicator,pattern]

theorem act_add (a b : Ks) (X : Obs) :
    act k a (act k b X) = act k (Parity.combine a b) X := by
  have hs : Tangent.Clique.guessAt (indicator (pattern b)) (pattern a) =
      indicator (pattern (Parity.combine a b)) := by
    rw [indicate,indicate,NativeFlip.guess_eq]
    funext i
    cases ha : a i <;> cases hb : b i <;> simp [NativeSpan.flipAt,pattern,Parity.combine,ha,hb]
  have hx (c : Fin M) (x : R) :
      Tangent.Clique.Direct.Flip.reflect (flag g pub (pattern a) c)
        (Tangent.Clique.Direct.Flip.reflect (flag g pub (pattern b) c) x) =
      Tangent.Clique.Direct.Flip.reflect (flag g pub (pattern (Parity.combine a b)) c) x := by
    refine Fin.addCases (m := pub) (n := N*((N+1)*(native k).levels))
      (fun _ ↦ ?_) (fun l ↦ ?_) c
    · simp [Tangent.Clique.Direct.Complement.flag,Tangent.Clique.Direct.Flip.reflect]
    · cases ha : a (selfKeyPosition N (native k).levels l).1 <;>
        cases hb : b (selfKeyPosition N (native k).levels l).1 <;>
        simp [Tangent.Clique.Direct.Complement.flag,pattern,Parity.combine,
          Tangent.Clique.Direct.Flip.reflect,ha,hb]
  unfold act
  conv_lhs => arg 4; rw [flipRaw]
  rw [Tangent.Clique.Direct.Complement.transform,hs,flipRaw]
  exact congrArg (· + _) (Prod.ext (funext fun _ ↦ funext fun _ ↦ hx _ _)
    (funext fun _ ↦ hx _ _))

def normal (X : Obs) := act k (select k X) X

theorem select_normal (X : Obs) : select k (normal k X) = fun _ ↦ false := by
  rw [normal,select_act]
  funext i
  simp [Parity.combine]

theorem normal_act (a : Ks) (X : Obs) : normal k (act k a X) = normal k X := by
  rw [normal,select_act,act_add]
  have he : Parity.combine (Parity.combine a (select k X)) a = select k X := by
    funext i
    cases ha : a i <;> simp [Parity.combine,ha]
  rw [he]
  rfl

theorem restore (X : Obs) : act k (select k X) (normal k X) = X :=
  NativeProtocol.invertible k _ X

/-- All distinguished mask words are even in this representative. -/
abbrev EvenView := {X : Obs // select k X = fun _ ↦ false}

def separate : Obs ≃ EvenView k × Ks where
  toFun X := (⟨normal k X,select_normal k X⟩,select k X)
  invFun y := act k y.2 y.1.1
  left_inv := restore k
  right_inv := by
    rintro ⟨⟨Y,hY⟩,a⟩
    have hz : normal k Y = Y := by
      unfold normal
      rw [hY]
      have he : pattern (fun _ : Fin N ↦ false) = ∅ := by simp [pattern]
      rw [act,he,Tangent.Clique.Direct.Complement.Single.empty]
    refine Prod.ext (Subtype.ext ((normal_act k a Y).trans hz)) ?_
    change select k (act k a Y) = a
    rw [select_act,hY]
    funext i
    simp [Parity.combine]

theorem uniform_split (F : Obs → Ks → ℝ) :
    (𝔼 X, F (normal k X) (select k X)) =
    𝔼 Y : EvenView k, 𝔼 a, F Y.1 a := by
  have h := Fintype.expect_equiv (separate k) (fun X ↦ F (normal k X) (select k X))
    (fun p ↦ F p.1.1 p.2) (fun _ ↦ rfl)
  conv_rhs at h => rw [← Finset.univ_product_univ,Finset.expect_product]
  exact h

local notation "cells" => Index N M W

theorem by_column (j : cells) :
    ∃ i : Fin N, ∀ (a : Ks) (X : Obs), bit j (act k a X) =
      bit j (act k (fun _ ↦ a i) X) := by
  have hn : 0 < N := by rw [dim_formula]; positivity
  let i := (NativeShift.owner k j.2.1).getD ⟨0,hn⟩
  refine ⟨i,fun a X ↦ ?_⟩
  let b : Ks := fun _ ↦ a i
  have hc : NativeShift.owner k j.2.1 = none ∨ NativeShift.owner k j.2.1 = some i := by
    unfold i
    cases NativeShift.owner k j.2.1 <;> simp
  have h₁ := NativeShift.owner_message k i a b rfl j.2.1 hc
  have h₂ : flag g pub (pattern a) j.2.1 = flag g pub (pattern b) j.2.1 := by
    suffices ∀ c : Fin M, (NativeShift.owner k c = none ∨ NativeShift.owner k c = some i) →
        flag g pub (pattern a) c = flag g pub (pattern b) c from this _ hc
    intro c
    refine Fin.addCases (m := pub) (n := N*((N+1)*(native k).levels))
      (fun _ ↦ ?_) (fun l ↦ ?_) c
    · simp [Tangent.Clique.Direct.Complement.flag]
    · intro he
      simp [NativeShift.owner] at he
      cases ha : a i <;> simp [Tangent.Clique.Direct.Complement.flag,pattern,he,b,ha]
  change _ = bit j (act k b X)
  rcases j with ⟨_|r,c,u⟩
  · simp only at h₁ h₂
    simp [act,bit,flipRaw,negateRows,stamp,indicate,bodyShift,h₁,h₂]
  · simp only at h₁ h₂
    let cell := fun z : Ks ↦ Tangent.Clique.Direct.Flip.reflect
      (flag g pub (pattern z) c) (X.1 r c) + (stamp g pub (indicator (pattern z))).1 r c
    have he : cell a = cell b := by simp [cell,stamp,maskShift,indicate,h₁,h₂]
    exact congrArg (fun y ↦ (word W y).getLsbD u) he

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrientation
