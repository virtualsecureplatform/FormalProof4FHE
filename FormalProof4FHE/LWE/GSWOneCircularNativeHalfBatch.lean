import FormalProof4FHE.LWE.GSWOneCircularNativeHalfError

/-! # Division by two with every other column retained -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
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

/-! ## The low mask bits contribute at most the dimension -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
local notation "coin" => ($ᵗ Bool)
variable (R : ℕ)

variable {n m : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

def roll (j : Pos) (A : Mask) : Mask :=
  fun i ↦ Function.update (A i) j (rotate (A i j))

omit [NeZero q] in
theorem roll_at (j : Pos) (A : Mask) (i : Fin n) :
    roll j A i j = rotate (A i j) := by simp [roll]

omit [NeZero q] in
theorem roll_ne (j : Pos) (A : Mask) {x : Pos} (hx : x ≠ j) (i : Fin n) :
    roll j A i x = A i x := by simp [roll,hx]

theorem roll_bijective (he : q = 2 * H) (j : Pos) :
    Function.Bijective (roll (q := q) (n := n) j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro A B h
  ext i x
  have hb : roll j A i x = roll j B i x := by rw [h]
  by_cases hx : x = j
  · subst x
    apply (rotate_bijective he).injective
    simpa only [roll_at] using hb
  simpa only [roll_ne j _ hx] using hb

def carry (s : K) (A : Mask) (j : Pos) : ℕ :=
  ∑ i, if s i then low (A i j) else 0

omit [NeZero q] in
theorem carry_bound (s : K) (A : Mask) (j : Pos) : carry s A j ≤ n := by
  unfold carry
  refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp)
  intro i _
  unfold low
  split <;> omega

theorem dot_eq (he : q = 2 * H) (s : K) (A : Mask) (j : Pos) :
    (binaryEmbed s ᵥ* A) j =
      2 * (binaryEmbed s ᵥ* roll j A) j + (carry s A j : Q) := by
  simp only [vecMul,dotProduct,carry,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [roll_at]
  cases hi : s i <;> simp [binaryEmbed,hi,twice_rotate he]

omit [NeZero q] in
theorem dot_ne (s : K) (A : Mask) (j : Pos) {x : Pos} (hx : x ≠ j) :
    (binaryEmbed s ᵥ* roll j A) x = (binaryEmbed s ᵥ* A) x := by
  simp only [vecMul,roll_ne j A hx]

def halve (j : Pos) (b h : Bool) (X : Raw) : Raw :=
  (roll j X.1, Function.update X.2 j (addTop h (reduce R b (X.2 j))))

def applyStep (j : Pos) (F : Test) : Test := fun X ↦ do
  let b ← coin
  let h ← coin
  F (halve R j b h X)

def applyTop (j : Pos) (F : Test) : Test := fun X ↦ do
  let h ← coin
  F (X + bump j (if h then highBit else 0))

end

/-! ## The column transformation in an arbitrary fixed context -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
variable (R : ℕ)
local notation "S" => UniformInterval.sample q R

variable {n m : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

def clean (j : Pos) (Z : Raw) := (∀ i, Z.1 i j = 0) ∧ Z.2 j = 0

def data (s : K) (A : Mask) (e : Body) (Z : Raw) : Raw := (A,binaryEmbed s ᵥ* A + e) + Z

def place (j : Pos) (X : Raw) (z : Q) : Raw :=
  (X.1, Function.update X.2 j z)

omit [NeZero q] in
theorem body_at (j : Pos) (Z : Raw) (hz : clean j Z) (s : K) (A : Mask) (e : Body) (z : Q) :
    (data s A (Function.update e j z) Z).2 j = (binaryEmbed s ᵥ* A) j + z := by
  simp only [data,Prod.snd_add,Pi.add_apply,Function.update_self,hz.2,add_zero]

omit [NeZero q] in
theorem halve_at (j : Pos) (Z : Raw) (hz : clean j Z)
    (s : K) (A : Mask) (e : Body) (z : Q) (b h : Bool) :
    halve R j b h (data s A (Function.update e j z) Z) =
      place j (data s (roll j A) e Z)
        (addTop h (reduce R b ((binaryEmbed s ᵥ* A) j + z))) := by
  refine Prod.ext ?_ (funext fun x ↦ ?_)
  · ext i x
    by_cases hx : x = j
    · subst x
      simp [halve,place,data,roll_at,hz.1]
    simp [halve,place,data,roll_ne j _ hx]
  by_cases hx : x = j
  · subst x
    simp only [halve,place,Function.update_self,body_at j Z hz]
  simp [halve,place,hx,data,dot_ne s A j hx]

omit [NeZero q] in
theorem top_at (j : Pos) (Z : Raw) (hz : clean j Z)
    (s : K) (A : Mask) (e : Body) (z : Q) (h : Bool) :
    data s A (Function.update e j z) Z + bump j (if h then highBit else 0) =
      place j (data s A e Z) (addTop h ((binaryEmbed s ᵥ* A) j + z)) := by
  refine Prod.ext (add_zero _) (funext fun x ↦ ?_)
  by_cases hx : x = j
  · subst x
    simp only [place,Prod.snd_add,bump,Pi.add_apply,Pi.single_eq_same,Function.update_self,
      body_at j Z hz]
    cases h <;> simp [addTop]
  simp [place,hx,data,bump]

theorem local_bound (he : q = 2 * H) (j : Pos) (Z : Raw) (hz : clean j Z)
    (s : K) (A : Mask) (e : Body) (F : Test) (t : ℕ) :
    |score (S t) (fun z ↦ applyStep R j F (data s A (Function.update e j z) Z)) -
      score (S t) (fun z ↦ applyTop j F (data s (roll j A) (Function.update e j z) Z))| ≤
      loss R t n := by
  simp only [applyStep,applyTop,halve_at R j Z hz,top_at j Z hz,dot_eq he s A j]
  exact single R he _ (fun x ↦ F (place j (data s (roll j A) e Z) x)) t (carry_bound s A j)

end

/-! ## Changing one public sample with all other columns fixed -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
variable (R : ℕ)
local notation "S" => UniformInterval.sample q R

variable {n m : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "IID" => ProbComp.sampleIID m

open NativePublic (run)

theorem refreshed (χ : ProbComp Q) (j : Pos) (s : K) (Z : Raw) (F : Test) :
    run χ s Z F = 𝔼 A : Mask, expectation (IID χ) fun e ↦
      score χ (fun z ↦ F (data s A (Function.update e j z) Z)) := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  exact (NativeHold.refresh_error χ j (fun e ↦ Pr[= true | F (data s A e Z)].toReal)).symm

theorem whole (he : q = 2 * H) (j : Pos) (s : K) (Z : Raw) (hz : clean j Z)
    (F : Test) (t : ℕ) :
    |run (S t) s Z (applyStep R j F) - run (S t) s Z (applyTop j F)| ≤ loss R t n := by
  rw [refreshed _ j,refreshed _ j]
  let G := fun A : Mask ↦ expectation (IID (S t)) fun e ↦
    score (S t) (fun z ↦ applyTop j F (data s A (Function.update e j z) Z))
  have h : (𝔼 A, G A) = 𝔼 A, G (roll j A) :=
    (Fintype.expect_equiv (Equiv.ofBijective _ (roll_bijective he j)) _ G fun _ ↦ rfl).symm
  rw [show (𝔼 A : Mask, expectation (IID (S t)) fun e ↦
    score (S t) (fun z ↦ applyTop j F (data s A (Function.update e j z) Z))) =
    𝔼 A, G (roll j A) from h]
  exact uniform_average _ _ fun A ↦ iid_average _ _ _ fun e _ ↦ local_bound R he j Z hz s A e F t

def after (F : Test) (j : Pos) (u : Q) : Test := fun X ↦ F (X + bump j u)

omit [NeZero q] in
theorem shift_half (j : Pos) (x : Raw) (u : Q) :
    (x + bump j (2*u)).1 = x.1 ∧ (x + bump j (2*u)).2 j = x.2 j + 2*u := by
  simp [bump]

theorem equivariant (he : q = 2 * H) (j : Pos) (u : Q) (F : Test) (X : Raw) :
    Pr[= true | applyStep R j F (X + bump j (2*u))].toReal =
      Pr[= true | applyStep R j (after F j u) X].toReal := by
  let f := fun x ↦ F (place j (roll j X.1,X.2) x)
  have hl (b h : Bool) : F (halve R j b h (X + bump j (2*u))) =
      f (addTop h (reduce R b (X.2 j + 2*u))) := by
    apply congrArg F
    refine Prod.ext ?_ (funext fun t ↦ ?_)
    · simp only [halve,place,(shift_half j X u).1]
    by_cases ht : t = j
    · subst t
      simp only [halve,place,Function.update_self,(shift_half j X u).2]
    simp [halve,place,bump,ht]
  have hr (b h : Bool) : after F j u (halve R j b h X) =
      f (addTop h (reduce R b (X.2 j) + u)) := by
    unfold after
    apply congrArg F
    refine Prod.ext (add_zero _) (funext fun t ↦ ?_)
    by_cases ht : t = j
    · subst t
      cases h <;> simp [halve,place,bump,addTop,add_right_comm]
    simp [halve,place,bump,ht]
  unfold applyStep
  simp only [hl,hr]
  rw [PartialSearch.event,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun b _ ↦ mask_eq he f ?_
  simp only [reduce,add_right_comm (X.2 j) (2*u)]
  linear_combination double_add he (X.2 j + (R:Q)) u

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
