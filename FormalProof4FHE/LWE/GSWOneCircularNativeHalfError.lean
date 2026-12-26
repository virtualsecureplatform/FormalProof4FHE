import FormalProof4FHE.LWE.GSWOneCircularNativePublicFamily

/-! # Halving a response with the finite interval error law -/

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

/-! ## Division by two modulo an even modulus -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
local notation "Func" => ZMod q → ProbComp Bool
local notation "coin" => ($ᵗ Bool)

def low (x : Q) : ℕ := x.val % 2

def half (x : Q) : Q := (x.val / 2 : ℕ)

def rotate (x : Q) : Q := half x + ↑(H * low x)

theorem twice_half (x : Q) : 2 * half x + ↑(low x) = x := by
  unfold half low
  rw [show (2 : Q) = ↑(2:ℕ) by norm_num,← Nat.cast_mul,← Nat.cast_add,Nat.div_add_mod,
    ZMod.natCast_zmod_val]

omit [NeZero q] in
theorem top_zero (he : q = 2 * H) : 2 * highBit = 0 := by
  rw [show (2 : Q) = ↑(2:ℕ) by norm_num,← Nat.cast_mul,← he,ZMod.natCast_self]

theorem twice_rotate (he : q = 2 * H) (x : Q) :
    2 * rotate x + ↑(low x) = x := by
  rw [rotate,mul_add,Nat.cast_mul,← mul_assoc,top_zero he,zero_mul,add_zero,twice_half]

theorem val_rotate (he : q = 2 * H) (x : Q) :
    (rotate x).val = x.val / 2 + H * low x := by
  unfold rotate half
  rw [← Nat.cast_add,ZMod.val_natCast_of_lt]
  have hx := x.val_lt
  have hh : low x < 2 := Nat.mod_lt _ (by decide)
  rcases (show low x = 0 ∨ low x = 1 by omega) with h|h <;>
    rw [h] <;> simp <;> omega

theorem rotate_bijective (he : q = 2 * H) : Function.Bijective (rotate (q := q)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h ↦ ?_,rfl⟩
  apply ZMod.val_injective
  have hh := congrArg ZMod.val h
  rw [val_rotate he,val_rotate he] at hh
  have hx := x.val_lt
  have hy := y.val_lt
  have hz (x : Q) : low x = 0 ∨ low x = 1 := by unfold low; omega
  rcases hz x with h₁|h₁ <;> rcases hz y with h₂|h₂ <;>
    rw [h₁,h₂] at hh <;> simp only [mul_zero,mul_one] at hh <;> unfold low at h₁ h₂ <;> omega

omit [NeZero q] in
theorem low_cast (he : q = 2 * H) (x : ℕ) : low (x : Q) = x % 2 := by
  simp only [low,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (show 2 ∣ q from ⟨H,he⟩)]

theorem low_add (he : q = 2 * H) (x y : Q) : low (x + 2*y) = low x := by
  have h : x + 2*y = ↑(x.val + 2*y.val) := by push_cast; simp
  rw [h,low_cast he,Nat.add_mul_mod_self_left]
  rfl

theorem double_add (he : q = 2 * H) (x y : Q) :
    2 * half (x + 2*y) = 2 * (half x + y) := by
  have h := twice_half (x+2*y)
  rw [low_add he] at h
  linear_combination h - twice_half x

theorem top_or_zero (he : q = 2 * H) (x : Q) (hx : 2*x = 0) :
    x = 0 ∨ x = highBit := by
  have h : q ∣ 2 * x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa using hx
  have hd : H ∣ x.val := by
    have hh : 2 * H ∣ 2 * x.val := by rwa [← he]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh
  obtain ⟨a,ha⟩ := hd
  have he' : a = 0 ∨ a = 1 := by
    by_contra hbad
    have hl := Nat.mul_le_mul_left H (show 2 ≤ a by omega)
    have := x.val_lt
    omega
  rw [← ZMod.natCast_zmod_val x,ha]
  rcases he' with h|h <;> simp [h]

def addTop (b : Bool) (x : Q) := if b then x + highBit else x

def maskTop (F : Func) : Func := fun x ↦ do
  let b ← coin
  F (addTop b x)

omit [NeZero q] in
theorem average (F : Func) (x : Q) :
    Pr[= true | maskTop F x].toReal =
      (Pr[= true | F x].toReal + Pr[= true | F (x + highBit)].toReal) / 2 := by
  simp only [maskTop,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [NativeColumn.fair_coin false]
  rfl

theorem mask_eq (he : q = 2 * H) (F : Func) {x y : Q} (h : 2*x = 2*y) :
    Pr[= true | maskTop F x].toReal = Pr[= true | maskTop F y].toReal := by
  rcases top_or_zero he (x-y) (by rw [mul_sub,h,sub_self]) with h₀|h₁
  · rw [sub_eq_zero.mp h₀]
  have hx : x = y + highBit := by rw [add_comm]; exact sub_eq_iff_eq_add.mp h₁
  rw [hx,average,average,add_assoc,← two_mul,top_zero he,add_zero,add_comm]

end

/-! ## An exact ticket permutation away from the last endpoint -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "Func" => ZMod q → ProbComp Bool
local notation "coin" => ($ᵗ Bool)
variable (R : ℕ)
local notation "Ticket" => Fin (2*R+1)
local notation "TicketPair" => Fin (2*R+1) × Bool
local notation "U" => UniformInterval.value q R

def recode (x : TicketPair) : TicketPair :=
  if h : x.1.val < 2*R then
    (⟨x.1.val / 2 + (if x.2 then R else 0),by split <;> omega⟩,decide (x.1.val % 2 = 1))
  else x

theorem recode_bijective : Function.Bijective (recode R) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  by_cases hx : x.val < 2*R <;> by_cases hy : y.val < 2*R
  · have h₁ := congrArg (fun z : TicketPair ↦ z.1.val) h
    have h₂ := congrArg Prod.snd h
    simp [recode,hx,hy] at h₁ h₂
    cases b <;> cases c <;> simp at h₁ ⊢ <;> omega
  · have h₁ := congrArg (fun z : TicketPair ↦ z.1.val) h
    cases b <;> simp [recode,hx,hy] at h₁ <;> omega
  · have h₁ := congrArg (fun z : TicketPair ↦ z.1.val) h
    cases c <;> simp [recode,hx,hy] at h₁ <;> omega
  simpa [recode,hx,hy] using h

def reduce (b : Bool) (x : Q) : Q :=
  half (x + (R:Q)) + (if b then (R:Q) else 0) - (R:Q)

def step (F : Func) : Func := fun x ↦ do
  let b ← coin
  maskTop F (reduce R b x)

theorem half_value (he : q = 2 * H) (z : Q) (x : ℕ) :
    2 * half (2*z + (x:Q)) = 2 * (z + ((x/2 : ℕ) : Q)) := by
  have h := twice_half (2*z + (x:Q))
  rw [add_comm (2*z) (x:Q),low_add he,low_cast he] at h
  have h₁ : 2 * (↑(x/2) : Q) + ↑(x%2) = ↑x := by
    rw [show (2 : Q) = ↑(2 : ℕ) by norm_num,← Nat.cast_mul,← Nat.cast_add,Nat.div_add_mod]
  rw [add_comm (2*z)]
  linear_combination h - h₁

theorem recode_value (he : q = 2 * H) (z : Q) (x : Ticket) (b : Bool) (hx : x.val < 2*R) :
    2 * reduce R b (2*z + U x) = 2 * (z + U (recode R (x,b)).1) := by
  simp only [reduce,UniformInterval.value,← add_sub_assoc,sub_add_cancel,
    recode,hx,↓reduceDIte]
  rw [mul_sub,mul_add,half_value he]
  push_cast
  split <;> ring

end

/-! ## The ticket endpoint and the bounded rejection sampler -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "Func" => ZMod q → ProbComp Bool
variable (R : ℕ)
local notation "Ticket" => Fin (2*R+1)
local notation "TicketPair" => Fin (2*R+1) × Bool
local notation "U" => UniformInterval.value q R
local notation "S" => UniformInterval.sample q R
local notation "D" => UniformInterval.draw q R

theorem ticket_error (he : q = 2 * H) (z : Q) (F : Func) :
    |score D (fun e ↦ step R F (2*z+e)) - score D (fun e ↦ maskTop F (z+e))| ≤
      1 / (2*R+1:ℝ) := by
  let f := fun x : TicketPair ↦ Pr[= true | maskTop F (reduce R x.2 (2*z + U x.1))].toReal
  let g := fun x : TicketPair ↦ Pr[= true | maskTop F (z + U x.1)].toReal
  have hl : score D (fun e ↦ step R F (2*z+e)) = 𝔼 x, f x := by
    simp only [score,UniformInterval.draw,step,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
      LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod,f]
  have hr : score D (fun e ↦ maskTop F (z+e)) = 𝔼 x, g (recode R x) := by
    refine Eq.trans (b := 𝔼 x, g x) ?_
      (Fintype.expect_equiv (Equiv.ofBijective _ (recode_bijective R)) _ _ fun _ ↦ rfl).symm
    simp only [score,UniformInterval.draw,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
      LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod,g,Finset.expect_const Finset.univ_nonempty]
  rw [hl,hr,← Finset.expect_sub_distrib]
  have hw : (𝔼 x : TicketPair, if x.1 = Fin.last (2*R) then (1:ℝ) else 0) = 1/(2*R+1:ℝ) := by
    rw [NativePad.avg_prod]
    change (𝔼 x : Ticket, 𝔼 _b : Bool, if x = Fin.last (2*R) then (1:ℝ) else 0) = _
    simp only [Finset.expect_const Finset.univ_nonempty]
    rw [Fintype.expect_eq_sum_div_card]
    simp
  rw [← hw]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  split
  · exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans (tvDist_le_one _ _)
  next hx =>
    have ht : x.1.val < 2*R := by
      have h : x.1.val ≠ 2*R := fun e ↦ hx (Fin.ext e)
      omega
    have h : f x = g (recode R x) := mask_eq he F (recode_value R he z x.1 x.2 ht)
    rw [h,sub_self,abs_zero]

theorem sample_right (t : ℕ) (F : Func) :
    |score D F - score (S t) F| ≤ (1/2:ℝ)^t := by
  rw [abs_sub_comm]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le _ _ _).trans (UniformInterval.sample_tvDist_le _ _ _))

theorem sample_left (t δ : ℕ) (F : Func) :
    |score (S t) (fun e ↦ F ((δ:Q) + e)) - score D F| ≤
      (1/2:ℝ)^t + (δ:ℝ)/(2*R+1:ℝ) := by
  refine (abs_sub_le _ (score D (fun e ↦ F ((δ:Q)+e))) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact sample_right R t _
  have hh := UniformInterval.shift_intCast_le q R (δ:ℤ)
  simp only [Int.natAbs_natCast,Int.cast_natCast,FiniteProduct.addShiftDistance] at hh
  have hb := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le F _ _).trans hh)
  simpa only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,score] using hb

noncomputable def loss (t n : ℕ) :=
  ((n:ℝ)+1)/(2*R+1:ℝ) + 2*(1/2:ℝ)^t

theorem single (he : q = 2 * H) (z : Q) (F : Func) (t : ℕ) {δ n : ℕ} (hd : δ ≤ n) :
    |score (S t) (fun e ↦ step R F (2*z+(δ:Q)+e)) -
      score (S t) (fun e ↦ maskTop F (z+e))| ≤ loss R t n := by
  have ha := sample_left R t δ (fun e ↦ step R F (2*z + e))
  simp only [← add_assoc (2*z)] at ha
  refine (abs_sub_le _ (score D (fun e ↦ step R F (2*z + e))) _).trans ?_
  refine (add_le_add ha ((abs_sub_le _ _ _).trans
    (add_le_add (ticket_error R he z F) (sample_right R t _)))).trans ?_
  have hh := div_le_div_of_nonneg_right (Nat.cast_le.mpr hd : (δ:ℝ) ≤ n)
    (show (0:ℝ) ≤ 2*R+1 by positivity)
  unfold loss
  rw [add_div]
  linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
