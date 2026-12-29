import FormalProof4FHE.LWE.GSWOneCircularFirstPairSecurity

/-! # One visible mask digit on the conditional binary table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstMask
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
open Tangent.Twin (fixed)
open PackedOrdinary (shift)
open IntervalBits (bitAt)
open Sketch (accept)

/-! ## One mask digit and an arbitrary public response shift -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin n
local notation "U" => Fin d
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (i : Fin d) (c : Fin n) (j : ℕ)

def digit (X : Tr) := bitAt k (X.1 i c) j

def patch : As := Matrix.of fun a t ↦
  (Pi.single i ((Pi.single c ((2:R)^j) : Ys) t) : U → R) a

def addMask : Tr := (patch i c j,0)

def addBody (c : Col) (j : ℕ) : Tr := (0,Pi.single c ((2:R)^j))

def turn (X : Tr) : Tr :=
  if digit i c j X then X - addMask i c j else X + addMask i c j

theorem entry (X : Tr) (a : U) (t : Col) :
    (X + addMask i c j).1 a t =
      X.1 a t + if a = i ∧ t = c then 2^j else 0 := by
  simp [addMask,patch,Pi.single_apply]
  split_ifs <;> simp_all

theorem next (X : Tr) (hj : j < width k) :
    digit i c j (X + addMask i c j) = !(digit i c j X) := by
  simp only [digit,entry,and_self,ite_true,IntervalBits.toggle k _ hj]

theorem prev (X : Tr) (hj : j < width k) :
    digit i c j (X - addMask i c j) = !(digit i c j X) := by
  have hh := next i c j (X - addMask i c j) hj
  rw [sub_add_cancel] at hh
  rw [hh,Bool.not_not]

theorem flips (X : Tr) (hj : j < width k) :
    digit i c j (turn i c j X) = !(digit i c j X) := by
  unfold turn
  split
  · exact prev i c j X hj
  exact next i c j X hj

theorem twice (hj : j < width k) : Function.Involutive (turn (k := k) i c j) := by
  intro X
  rw [turn,flips i c j X hj]
  cases hm : digit i c j X <;> simp [turn,hm]

theorem rest (X : Tr) (a : U) (t : Col) (v : ℕ)
    (hj : j < width k) (hv : v < width k)
    (hne : ¬(a = i ∧ t = c ∧ v = j)) :
    bitAt k ((turn i c j X).1 a t) v = bitAt k (X.1 a t) v := by
  have hh (Y : Tr) (hy : digit i c j Y = false) :
      bitAt k ((Y + addMask i c j).1 a t) v = bitAt k (Y.1 a t) v := by
    rw [entry]
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      exact IntervalBits.other k _ hj hv hy fun h ↦ hne ⟨rfl,rfl,h⟩
    rw [add_zero]
  unfold turn
  split
  · rename_i h
    have hx := hh (X - addMask i c j) (by rw [prev i c j X hj,h]; rfl)
    rw [sub_add_cancel] at hx
    exact hx.symm
  exact hh X (by simp_all)

theorem response (X : Tr) : (turn i c j X).2 = X.2 := by
  unfold turn
  split <;> simp [addMask]

def mask (A : As) : As := (turn i c j (A,0)).1

theorem first (X : Tr) : turn i c j X = (mask i c j X.1,X.2) := by
  refine Prod.ext ?_ (response i c j X)
  simp only [mask,turn,digit]
  by_cases h : bitAt k (X.1 i c) j = true <;> simp only [h,ite_true] <;> rfl

theorem involution (hj : j < width k) : Function.Involutive (mask (k := k) i c j) := by
  intro A
  have he := twice i c j hj (A,0)
  rw [first,first] at he
  exact congrArg Prod.fst he

def check (F : Test) (X : Tr) :=
  if digit i c j X then FirstStable.no (fun Y ↦ F (Y + addBody c j)) X else F X

noncomputable def balance (F : Test) (X : Tr) :=
  accept (check i c j F X) - accept (check i c j F (turn i c j X))

noncomputable def change (c : Col) (j : ℕ) (F : Test) (X : Tr) :=
  accept (F X) - accept (F (X + addBody c j))

def together (X : Tr) : Tr :=
  if digit i c j X then X - (addMask i c j + addBody c j)
  else X + (addMask i c j + addBody c j)

theorem paired (hj : j < width k) (F : Test) (X : Tr) :
    balance i c j F X + balance i c j F (together i c j X) =
      change c j F X + change c j F (together i c j X) := by
  have he : digit i c j (together i c j X) = !(digit i c j X) := by
    have h (Y : Tr) : digit i c j (Y + addBody c j) = digit i c j Y := by simp [digit,addBody]
    have h' (Y : Tr) : digit i c j (Y - addBody c j) = digit i c j Y := by simp [digit,addBody]
    unfold together
    split
    · rw [← sub_sub,h',prev i c j X hj]
    rw [← add_assoc,h,next i c j X hj]
  simp only [balance,change,check,flips i c j _ hj,he]
  unfold turn
  rw [he]
  have ha : X - (addMask i c j + addBody c j) + addMask i c j + addBody c j = X := by abel
  have hb : X + (addMask i c j + addBody c j) - addMask i c j = X + addBody c j := by abel
  have hc : X - (addMask i c j + addBody c j) + addBody c j = X - addMask i c j := by abel
  have hd := add_assoc X (addMask i c j) (addBody c j)
  cases hx : digit i c j X <;>
    simp [together,hx,FirstStable.complement,ha,hb,hc,hd] <;> ring

end

/-! ## Exact average of one mask change for a fixed secret and tape -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (i : Fin d) (c : Fin n) (j : ℕ)

def draw (s : Ks) (f : Ys) (A : As) : Tr := (A,binaryEmbed s ᵥ* A + f)

theorem inserted (s : Ks) :
    binaryEmbed s ᵥ* patch (k := k) i c j =
      if s i then Pi.single c ((2:R)^j) else 0 := by
  funext t
  change binaryEmbed s ⬝ᵥ Pi.single i ((Pi.single c ((2:R)^j) : Ys) t) = _
  rw [dotProduct_single]
  cases h : s i <;> simp [binaryEmbed,h]

theorem moved (s : Ks) (f : Ys) (A : As) :
    draw s f (mask i c j A) = if s i then together i c j (draw s f A)
      else turn i c j (draw s f A) := by
  by_cases h : bitAt k (A i c) j = true <;> cases hs : s i <;>
    simp [draw,mask,turn,together,digit,addMask,addBody,h,hs,vecMul_add,vecMul_sub,
      inserted] <;> abel

theorem mid {V : Type} [Fintype V] (e : V ≃ V) (g h : V → ℝ)
    (hh : ∀ v, g v + g (e v) = h v + h (e v)) :
    (𝔼 v, g v) = 𝔼 v, h v := by
  have hs (u : V → ℝ) : (𝔼 v, u (e v)) = 𝔼 v, u v :=
    Fintype.expect_equiv e _ _ (fun _ ↦ rfl)
  have ht := Finset.expect_congr (s := Finset.univ) rfl (fun v _ ↦ hh v)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,hs,hs] at ht
  linarith

theorem active (hj : j < width k) (s : Ks) (f : Ys) (F : Test) :
    (𝔼 A, balance i c j F (draw s f A)) =
      if s i then 𝔼 A, change c j F (draw s f A) else 0 := by
  let e := (involution i c j hj).toPerm _
  cases hs : s i
  · rw [ite_eq_right (by decide : ¬ false = true),← Finset.expect_const
      (ι := As) Finset.univ_nonempty (0:ℝ)]
    refine mid e _ _ fun A ↦ ?_
    change _ + balance i c j F (draw s f (mask i c j A)) = _
    rw [moved,hs,ite_eq_right (by decide : ¬ false = true)]
    simp only [balance,twice i c j hj _]
    ring
  rw [ite_eq_left rfl]
  refine mid e _ _ fun A ↦ ?_
  change _ + balance i c j F (draw s f (mask i c j A)) =
    _ + change c j F (draw s f (mask i c j A))
  rw [moved,hs,ite_eq_left rfl]
  exact paired i c j hj F _

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstMask
