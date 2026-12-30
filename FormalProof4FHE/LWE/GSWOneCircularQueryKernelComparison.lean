import FormalProof4FHE.LWE.GSWOneCircularQueryCharacterBound

/-! # Exact first harmonic transfer with one common mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QueryKernel
open Finset Matrix
open GSWSelfKey Prediction GSWSampling
open DigitRound (chop)
open HelperEntropy (high)
open QueryCharacter (factor digit test)

/-! ## Uniform digits and the selected low sum -/

section
variable {d q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Ks" => Bits d
local notation "Vec" => Fin d → ZMod q
local notation "Mask" => Fin d → ZMod v
local notation "Ticket" => Fin d → ZMod u

def low (q : ℕ) (B : Ticket) : Fin d → ZMod q := fun i ↦ (↑(B i).val:ZMod q)
def sumLow (q : ℕ) (B : Ticket) : ZMod q := ∑ i, (↑(B i).val:ZMod q)
def join (hq : q = u*v) (C : Ticket) (a : Mask) : Vec := low q C + (high hq ∘ a)

theorem coordinates (hq : q = u*v) (F : Vec → ℝ) :
    (𝔼 a, F a) = 𝔼 C : Ticket, 𝔼 A : Mask, F (join hq C A) := by
  let g : (Ticket) × (Mask) → (Vec) := fun z ↦ join hq z.1 z.2
  have hb : Function.Bijective g := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro a
      exact ⟨(fun i ↦ ((a i).val:U),chop u v ∘ a),funext fun i ↦
        (DigitRound.split hq (a i)).symm⟩
    simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card,← mul_pow,hq]
  have he := Fintype.expect_equiv (Equiv.ofBijective g hb) (fun z ↦ F (g z)) F fun _ ↦ rfl
  rw [NativePad.avg_prod] at he
  exact he.symm

theorem response (hq : q = u*v) (F : R → ℝ) :
    (𝔼 x, F x) = 𝔼 i : U, 𝔼 y : V, F ((i.val:R)+ high hq y) := by
  let g := fun z : U × V ↦ (z.1.val:R)+ high hq z.2
  have hb : Function.Bijective g := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨fun x ↦ ⟨((x.val:U),chop u v x),(DigitRound.split hq x).symm⟩,
      by simp only [Fintype.card_prod,ZMod.card,hq]⟩
  have he := Fintype.expect_equiv (Equiv.ofBijective g hb) (fun z ↦ F (g z)) F fun _ ↦ rfl
  rw [NativePad.avg_prod] at he
  exact he.symm

def pick (s : Ks) (B C : Ticket) : Ticket := fun i ↦ if s i then C i else B i

omit [NeZero u] in
theorem back (s : Ks) (B C : Ticket) : pick s (pick s B C) (pick s C B) = B := by
  funext i
  cases hi : s i <;> simp [pick,hi]

def swap (s : Ks) : (Ticket) × (Ticket) ≃ (Ticket) × (Ticket) where
  toFun z := (pick s z.1 z.2,pick s z.2 z.1)
  invFun z := (pick s z.1 z.2,pick s z.2 z.1)
  left_inv _ := Prod.ext (back s _ _) (back s _ _)
  right_inv _ := Prod.ext (back s _ _) (back s _ _)

theorem uniform_pick (s : Ks) (F : (Ticket) → ℝ) :
    (𝔼 B : Ticket, 𝔼 C : Ticket, F (pick s B C)) = 𝔼 C, F C := by
  have he := Fintype.expect_equiv (swap s) (fun z ↦ F (pick s z.1 z.2))
    (fun z ↦ F z.1) fun _ ↦ rfl
  rw [NativePad.avg_prod,NativePad.avg_prod (fun z : (Ticket) × (Ticket) ↦ F z.1)] at he
  simpa only [expect_const univ_nonempty] using he

omit [NeZero q] [NeZero u] in
theorem selected (s : Ks) (B C : Ticket) :
    binaryEmbed s ⬝ᵥ (low q C - low q B) + sumLow q B = sumLow q (pick s B C) := by
  rw [dotProduct,sumLow,← sum_add_distrib,sumLow]
  refine sum_congr rfl fun i _ ↦ ?_
  cases hi : s i <;> simp [binaryEmbed,low,pick,hi]

end

/-! ## Two rounded responses and the original phase under the same mask -/

section
variable {d q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Ks" => Bits d
local notation "Vec" => Fin d → ZMod q
local notation "Mask" => Fin d → ZMod v
local notation "Ticket" => Fin d → ZMod u
local notation "Call" => ZMod q → (Fin d → ZMod v) → ZMod v → ZMod v → ℝ

def mask (v : ℕ) (B : Ticket) (X : Vec) := chop u v ∘ (X + low q B)
def reply (v : ℕ) (B : Ticket) (x : R) := chop u v (x+sumLow q B)
def error (q : ℕ) (C : Ticket) (i : U) := (i.val:ZMod q)-sumLow q C

omit [NeZero q] in
theorem cut (hq : q = u*v) (B C : Ticket) (A : Mask) :
    mask v B (join hq C A - low q B) = A := by
  rw [mask,sub_add_cancel]
  exact funext fun i ↦ DigitRound.chop_join hq (C i) (A i)

omit [NeZero q] in
theorem trim (hq : q = u*v) (B : Ticket) (i : U) (y : V) :
    reply v B ((i.val:R) + high hq y - sumLow q B) = y := by
  rw [reply,sub_add_cancel,DigitRound.chop_join hq]

omit [NeZero q] [NeZero u] in
theorem residual (hq : q = u*v) (s : Ks) (B C : Ticket) (A : Mask) (i : U) (y : V) :
    (i.val:R) + high hq y - sumLow q B - binaryEmbed s ⬝ᵥ (join hq C A - low q B) =
      high hq (y - binaryEmbed s ⬝ᵥ A) + error q (pick s B C) i := by
  have he : high hq y - binaryEmbed s ⬝ᵥ (high hq ∘ A) =
      high hq (y - binaryEmbed s ⬝ᵥ A) := CoarseQuery.inflated hq s (A,y)
  rw [← he,error,← selected,join,dotProduct_sub,dotProduct_add,dotProduct_sub]
  abel

def call (s : Ks) (F : Call) (B : Ticket) (A : Vec) (y z : R) :=
  F (y - binaryEmbed s ⬝ᵥ A) (mask v B A) (reply v B y) (reply v B z)

def result (hq : q = u*v) (s : Ks) (F : Call) (C : Ticket) (A : Mask) (i : U) (y z : V) :=
  F (high hq (y-binaryEmbed s ⬝ᵥ A) + error q C i) A y z

theorem fixed (hq : q = u*v) (s : Ks) (F : Call) (B : Ticket) :
    (𝔼 A : Vec, 𝔼 y : R, 𝔼 z : R, call s F B A y z) =
      𝔼 C : Ticket, 𝔼 A : Mask, 𝔼 i : U, 𝔼 y : V, 𝔼 z : V,
        result hq s F (pick s B C) A i y z := by
  have reindex (f : R → ℝ) : (𝔼 x, f x) =
      𝔼 i : U, 𝔼 y : V, f ((i.val:R)+high hq y - sumLow q B) := by
    refine Eq.trans ?_ (response hq (fun x ↦ f (x-sumLow q B)))
    exact (Fintype.expect_equiv (Equiv.subRight (sumLow q B)) _ _ (fun _ ↦ rfl)).symm
  rw [← Fintype.expect_equiv (Equiv.subRight (low q B))
    (fun A ↦ 𝔼 y : R, 𝔼 z : R, call s F B (A-low q B) y z) _ (fun _ ↦ rfl),coordinates hq]
  refine expect_congr rfl fun C _ ↦ expect_congr rfl fun A _ ↦ ?_
  rw [reindex]
  refine expect_congr rfl fun i _ ↦ expect_congr rfl fun y _ ↦ ?_
  rw [reindex]
  simp only [call,residual hq,cut hq,trim hq,result,expect_const univ_nonempty]

theorem law (hq : q = u*v) (s : Ks) (F : Call) :
    (𝔼 B : Ticket, 𝔼 A : Vec, 𝔼 y : R, 𝔼 z : R, call s F B A y z) =
      𝔼 A : Mask, 𝔼 y : V, 𝔼 z : V, 𝔼 C : Ticket, 𝔼 i : U,
        result hq s F C A i y z := by
  simp only [fixed hq]
  rw [uniform_pick s (fun C ↦ 𝔼 A, 𝔼 i, 𝔼 y, 𝔼 z, result hq s F C A i y z),expect_comm]
  refine expect_congr rfl fun A _ ↦ ?_
  simp_rw [← NativePad.avg_prod (fun w : (Ticket) × U ↦ 𝔼 y, 𝔼 z, result hq s F w.1 A w.2 y z)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [expect_comm]
  simp only [NativePad.avg_prod]

end

/-! ## First harmonic on a rounded mask with two independent responses -/

section
variable {d q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Ks" => Bits d
local notation "Vec" => Fin d → ZMod q
local notation "Mask" => Fin d → ZMod v
local notation "Ticket" => Fin d → ZMod u
local notation "ψ" => ZMod.stdAddChar

theorem complex_sum (C : Ticket) :
    ψ (-sumLow q C) = ∏ i, ψ (-(↑(C i).val:R)) := by
  have hh (A : Finset (Fin d)) :
      ψ (∑ i ∈ A, -(↑(C i).val:R)) = ∏ i ∈ A, ψ (-(↑(C i).val:R)) := by
    induction A using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert a B ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]
  rw [sumLow,← sum_neg_distrib,hh]

theorem multiplier :
    (𝔼 C : Ticket, ψ (-sumLow q C)) = digit q u true ^ d := by
  let f := fun (_ : Fin d) (x : U) ↦ ψ (-(x.val:R))
  have he (C : Ticket) : ψ (-sumLow q C) = ∏ i, f i (C i) := complex_sum C
  simp only [he,Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f]
  simp [f,digit,Fintype.expect_eq_sum_div_card,div_pow,ZMod.card]

theorem weighted (hq : q = u*v) (b : ℂ) (x : V) :
    (𝔼 C : Ticket, 𝔼 i : U, test b (high hq x + error q C i)) =
      test (b * factor q u d) x := by
  simp only [test,error,sub_eq_add_neg,AddChar.map_add_eq_mul,QueryCharacter.lift hq,
    ← QueryCharacter.real_mean,← mul_expect,← expect_mul,multiplier]
  have he : (𝔼 i : U, ψ (i.val:R)) = digit q u false := rfl
  rw [he,QueryCharacter.factor]
  congr 1
  ring

def payment (h a f : ℝ) : ℝ := h*(a*f)-f^2

theorem fee (hq : q = u*v) (b : ℂ) (x : V) (h f : ℝ) :
    (𝔼 C : Ticket, 𝔼 i : U, payment h (test b (high hq x + error q C i)) f) =
      payment h (test (b * factor q u d) x) f := by
  simp only [payment,expect_sub_distrib,← mul_expect,← expect_mul,
    expect_const univ_nonempty,weighted hq]

theorem comparison (hq : q = u*v) (b : ℂ) (s : Ks) (h : ℝ)
    (F : (Mask) → V → V → ℝ) :
    (𝔼 B : Ticket, 𝔼 A : Vec, 𝔼 y : R, 𝔼 z : R,
      payment h (test b (y - binaryEmbed s ⬝ᵥ A))
        (F (mask v B A) (reply v B y) (reply v B z))) =
      𝔼 A : Mask, 𝔼 y : V, 𝔼 z : V,
        payment h (test (b * factor q u d) (y - binaryEmbed s ⬝ᵥ A)) (F A y z) := by
  have h₀ := law hq s (fun x A y z ↦ payment h (test b x) (F A y z))
  simpa only [call,result,fee hq] using h₀

end

end FormalProof4FHE.LWE.GSWOneCircular.QueryKernel
