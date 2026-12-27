import FormalProof4FHE.LWE.GSWOneCircularQuadraticMeasurementsSecurity

/-! # Bracketing a cyclic high bit with smooth averages -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CyclicIntervals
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

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open ResponseEnergy (rate)
open QuadraticCover (Cover Compact)
open QuadraticKernel (error)

/-! ## Cyclic sliding averages with an exact one-step estimate -/

section

variable {q : ℕ}
local notation "R" => ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

noncomputable def slide (f : R → ℝ) (m : ℕ) (x : R) :=
  𝔼 i : Fin (m+1), f (x+(i.val:R))

theorem formula (f : R → ℝ) (m : ℕ) (x : R) :
    slide f m x = (∑ i ∈ Finset.range (m+1), f (x+(i:R))) / ((m:ℝ)+1) := by
  rw [slide,Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact congrArg (fun v : ℝ ↦ v / ((m:ℝ)+1)) (Fin.sum_univ_eq_sum_range (fun i ↦ f (x+(i:R))) _)

theorem step (f : R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (m : ℕ) (x : R) :
    |slide f m (x+1) - slide f m x| ≤ 1 / ((m:ℝ)+1) := by
  have he (i : ℕ) : f (x+1+(i:R)) = f (x+((i+1:ℕ):R)) := by
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,add_right_comm]
  rw [formula,formula,← sub_div,abs_div,abs_of_pos (show 0 < (m:ℝ)+1 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_range_succ,Finset.sum_range_succ' (fun i ↦ f (x+(i:R))) m]
  simp_rw [he,add_sub_add_left_eq_sub]
  exact abs_le.mpr ⟨by linarith [(hf (x+((m+1:ℕ):R))).1,(hf (x+(0:ℕ))).2],
    by linarith [(hf (x+((m+1:ℕ):R))).2,(hf (x+(0:ℕ))).1]⟩

theorem forward (f : R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (m : ℕ) (x : R) (j : ℕ) :
    |slide f m (x+(j:R)) - slide f m x| ≤ (j:ℝ) / ((m:ℝ)+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_div,add_comm ((j:ℝ)/_)]
    exact (abs_sub_le _ _ _).trans (add_le_add (step f hf m _) ih)

theorem smooth (f : R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (m : ℕ) (x y : R) :
    |slide f m x - slide f m y| ≤ ((mag (x-y)).natAbs:ℝ) / ((m:ℝ)+1) := by
  generalize hz : mag (x-y) = z
  have he : (z:R) = x-y := by rw [← hz,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  cases z with
  | ofNat j =>
    change _ ≤ (j:ℝ) / _
    change ((j:ℤ):R) = x-y at he
    have h : y+(j:R) = x := by rw [← Int.cast_natCast,he,add_sub_cancel]
    exact h ▸ forward f hf m y j
  | negSucc j =>
    have h : x+((j+1:ℕ):R) = y := by
      have ht : (-((j+1:ℕ):R)) = x-y := by simpa only [Int.cast_negSucc] using he
      rw [← neg_neg ((j+1:ℕ):R),ht,neg_sub,add_sub_cancel]
    rw [abs_sub_comm]
    exact h ▸ forward f hf m x (j+1)

end

/-! ## A cyclic threshold and its two boundary bands -/

section

variable {q : ℕ} [NeZero q]
local notation "R" => ZMod q

/-- The upper semicircle for an even modulus. -/
def highBit (x : R) := decide (q/2 ≤ x.val)

theorem shifted (x : R) {t : ℕ} (ht : t < q) :
    (x+(t:R)).val = if x.val+t < q then x.val+t else x.val+t-q := by
  have hz := ZMod.val_natCast_of_lt ht
  split
  · rw [ZMod.val_add_of_lt (by omega),hz]
  rw [ZMod.val_add_of_le (by omega),hz]

theorem inside (hq : q = 2*(q/2)) (x : R) {m t : ℕ} (hm : m ≤ q/2) (ht : t ≤ m)
    (h : highBit x = highBit (x+(m:R))) : highBit (x+(t:R)) = highBit x := by
  have hn := NeZero.pos q
  have ha := x.val_lt
  simp only [highBit,decide_eq_decide,shifted x (show m < q by omega),
    shifted x (show t < q by omega)] at h ⊢
  split_ifs at * <;> omega

theorem bracket (hq : q = 2*(q/2)) (x : R) {m t : ℕ} (hm : m ≤ q/2) (ht : t ≤ m)
    (h : highBit (x+(t:R)-(m:R)) = highBit (x+(t:R))) : highBit x = highBit (x+(t:R)) := by
  have hh := inside hq (x+(t:R)-(m:R)) hm (Nat.sub_le m t)
  rw [sub_add_cancel,Nat.cast_sub ht,sub_add_sub_cancel,add_sub_cancel_right] at hh
  exact (hh h).trans h

theorem boundary (hq : q = 2*(q/2)) (x : R) {m : ℕ} (hm : m ≤ q/2)
    (h : highBit x ≠ highBit (x+(m:R))) :
    x.val ∈ Set.Ico (q/2-m) (q/2) ∨ x.val ∈ Set.Ico (q-m) q := by
  have hn := NeZero.pos q
  have ha := x.val_lt
  simp only [highBit,ne_eq,decide_eq_decide,shifted x (show m < q by omega)] at h
  simp only [Set.mem_Ico]
  split_ifs at h <;> omega

def bad (q m : ℕ) [NeZero q] :=
  Finset.univ.filter fun x : ZMod q ↦ highBit x ≠ highBit (x+(m:ZMod q))

theorem count_bad (hq : q = 2*(q/2)) {m : ℕ} (hm : m ≤ q/2) :
    (bad q m).card ≤ 2*m := by
  let S := Finset.Ico (q/2-m) (q/2) ∪ Finset.Ico (q-m) q
  have h : (bad q m).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn ZMod.val
    · intro x hx
      have ht := boundary hq x hm (Finset.mem_filter.mp hx).2
      simpa only [S,Finset.mem_coe,Finset.mem_union,Finset.mem_Ico,Set.mem_Ico] using ht
    exact ZMod.val_injective q |>.injOn
  refine h.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

end

/-! ## Lower and upper tests obtained from two shifted evaluations -/

section

variable {q : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

def join (up a b : Bool) := if up then a || b else a && b

noncomputable def bit (a : Bool) : ℝ := if a then 1 else 0

def endpoints (up : Bool) (m : ℕ) (g : Bool → Bool) (x : R) :=
  join up (g (highBit (x-(m:R)))) (g (highBit x))

/-- For each random offset, take the conjunction or disjunction of two endpoint tests. -/
noncomputable def curve (up : Bool) (m : ℕ) (g : Bool → Bool) (x : R) :=
  slide (fun z ↦ bit (endpoints up m g z)) m x

theorem unit (a : Bool) : 0 ≤ bit a ∧ bit a ≤ 1 := by cases a <;> simp [bit]

omit [NeZero q] in
theorem curve_smooth (up : Bool) (m : ℕ) (g : Bool → Bool) (x y : R) :
    |curve up m g x - curve up m g y| ≤ ((mag (x-y)).natAbs:ℝ)/((m:ℝ)+1) :=
  smooth _ (fun z ↦ unit (endpoints up m g z)) _ _ _

theorem sandwich_at (hq : q = 2*(q/2)) {m : ℕ} (hm : m ≤ q/2)
    (g : Bool → Bool) (x : R) (t : Fin (m+1)) :
    bit (endpoints false m g (x+(t.val:R))) ≤ bit (g (highBit x)) ∧
      bit (g (highBit x)) ≤ bit (endpoints true m g (x+(t.val:R))) := by
  have h := bracket hq x hm (show t.val ≤ m by omega)
  unfold endpoints
  generalize highBit (x+(t.val:R)-(m:R)) = a at h ⊢
  generalize highBit (x+(t.val:R)) = b at h ⊢
  generalize highBit x = c at h ⊢
  have hh : c = a ∨ c = b := (show ∀ a b c : Bool, (a = b → c = b) →
      c = a ∨ c = b by decide) a b c h
  rcases hh with hc|hc <;> subst c <;> cases g a <;> cases g b <;> norm_num [bit,join]

theorem sandwich (hq : q = 2*(q/2)) {m : ℕ} (hm : m ≤ q/2) (g : Bool → Bool) (x : R) :
    curve false m g x ≤ bit (g (highBit x)) ∧ bit (g (highBit x)) ≤ curve true m g x :=
  ⟨Finset.expect_le Finset.univ_nonempty fun t _ ↦ (sandwich_at hq hm g x t).1,
    Finset.le_expect Finset.univ_nonempty fun t _ ↦ (sandwich_at hq hm g x t).2⟩

theorem band (m : ℕ) (g : Bool → Bool) (x : R) :
    bit (endpoints true m g x) - bit (endpoints false m g x) ≤
      if x-(m:R) ∈ bad q m then (1:ℝ) else 0 := by
  split
  · have ha := (unit (endpoints true m g x)).2
    have hb := (unit (endpoints false m g x)).1
    linarith only [ha,hb]
  rename_i h
  simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,sub_add_cancel,ne_eq,not_not] at h
  simp only [endpoints,h,join,ite_true,Bool.false_eq_true,ite_false,Bool.and_self,Bool.or_self,
    sub_self,le_refl]

theorem gap (hq : q = 2*(q/2)) {m : ℕ} (hm : m ≤ q/2) (g : Bool → Bool) :
    (𝔼 x : R, (curve true m g x - curve false m g x)) ≤ 2*(m:ℝ)/q := by
  let B := bad q m
  have hh : (𝔼 z : R, if z ∈ B then (1:ℝ) else 0) ≤ 2*(m:ℝ)/q := by
    rw [Fintype.expect_eq_sum_div_card,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,
      nsmul_eq_mul,mul_one,ZMod.card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast count_bad hq hm) (by positivity)
  simp only [curve,slide,← Finset.expect_sub_distrib]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
  refine (Finset.expect_le_expect fun x _ ↦ band m g (x+(i.val:R))).trans ?_
  refine le_trans (le_of_eq ?_) hh
  exact Fintype.expect_equiv (Equiv.addRight ((i.val:R)-(m:R))) _ _ fun x ↦ by
    simp only [Equiv.coe_addRight,← add_sub_assoc,B]

end

end FormalProof4FHE.LWE.GSWOneCircular.CyclicIntervals
