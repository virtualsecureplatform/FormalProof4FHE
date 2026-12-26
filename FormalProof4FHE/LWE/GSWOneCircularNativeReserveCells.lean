import FormalProof4FHE.LWE.GSWOneCircularNativeBitGame

/-! # Counting secret choices after adaptive disclosure of hint digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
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

open NativePad (length base hint test rate Test Efficient)
open NativeUnit (unitAt)
open LeftoverHash (binarySubsetSum)
open NativeDouble (free same label response table)
open NativeHints (reserve)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

/-! ## Concentration of the positions where adding a bit produces no carry -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "R" => ZMod (base k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Half" => (1/2:ℝ)^k
local notation "Sets" => Finset (Fin (dimension k))

/-- With a fixed hint, each secret bit independently specifies whether
the subset sum in this position was even. The selected positions may
depend on the entire hint. -/
noncomputable def countFree (h : V) (U : Sets) (s : Ks) :=
  (free k U (h - binaryEmbed s)).card

def Enough (b r : ℕ) :=
  2 * (reserve k + b) ≤ r ∧ 2 * r * k ≤ (r - 2 * (reserve k + b))^2

noncomputable def sign (z : R) (a : Bool) : ℝ :=
  if (z - if a then 1 else 0).val % 2 = 0 then -1 else 1

theorem sign_pair (z : R) : sign k z true = -sign k z false := by
  have he := NativeDouble.odd_add k (z-1)
  rw [sub_add_cancel] at he
  simp only [sign,ite_true,Bool.false_eq_true,ite_false,sub_zero,he]
  split_ifs <;> first | omega | norm_num

theorem sign_moment (z : R) (x : ℝ) :
    (𝔼 a, Real.exp (x * sign k z a)) = Real.cosh x := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,
    Nat.cast_ofNat,sign_pair,Real.cosh_eq]
  simp only [sign,Bool.false_eq_true,ite_false,sub_zero]
  split <;> simp [add_comm]

theorem difference (h : V) (U : Sets) (s : Ks) :
    (U.card : ℝ) - 2 * countFree k h U s = ∑ i ∈ U, sign k (h i) (s i) := by
  have he (i : Fin N) : sign k (h i) (s i) =
      1 - 2 * (if ((h - binaryEmbed s : V) i).val % 2 = 0 then (1:ℝ) else 0) := by
    simp only [sign,Pi.sub_apply,binaryEmbed]
    split_ifs <;> norm_num
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    nsmul_eq_mul,mul_one,countFree,free]

theorem moment (h : V) (U : Sets) (x : ℝ) :
    (𝔼 s : Ks, Real.exp (x * ((U.card : ℝ) - 2 * countFree k h U s))) =
      (Real.cosh x)^U.card := by
  let f := fun (i : Fin N) (a : Bool) ↦ if i ∈ U then Real.exp (x * sign k (h i) a) else 1
  have hp (s : Ks) : Real.exp (x * ((U.card : ℝ) - 2 * countFree k h U s)) =
      ∏ i, f i (s i) := by
    simp only [difference,Finset.mul_sum,Real.exp_sum,f,← Finset.prod_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [hp]
  refine (NativeDouble.prod_mean f).trans ?_
  have he (i : Fin N) : (𝔼 a, f i a) = if i ∈ U then Real.cosh x else 1 := by
    by_cases hi : i ∈ U
    · simp only [f,ite_eq_left hi,sign_moment]
    simp [f,hi]
  simp only [he,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_const]

noncomputable def tilt (h : V) (U : Sets) (x : ℝ) (s : Ks) :=
  Real.exp (x * ((U.card : ℝ) - 2 * countFree k h U s) - (U.card : ℝ) * (x^2 / 2))

theorem tilt_mean (h : V) (U : Sets) (x : ℝ) :
    (𝔼 s, tilt k h U x s) ≤ 1 := by
  simp only [tilt,Real.exp_sub,← Finset.expect_div,moment,Real.exp_nat_mul]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _

theorem exponent {r b j : ℕ} (he : Enough k b r) (hj : j < reserve k + b) :
    let x := ((r:ℝ) - 2 * (reserve k + b : ℕ)) / r
    (k:ℝ) ≤ x * ((r:ℝ) - 2 * j) - r * (x^2 / 2) := by
  obtain ⟨hr,hs⟩ := he
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : (2:ℝ) * (reserve k + b : ℕ) ≤ r := by exact_mod_cast hr
  have h₂ : (2:ℝ) * r * k ≤ ((r:ℝ) - 2 * (reserve k + b : ℕ))^2 := by
    rw [← show ((2 * (reserve k + b) : ℕ) : ℝ) = 2 * (reserve k + b : ℕ) by push_cast; rfl,
      ← Nat.cast_sub hr]
    exact_mod_cast hs
  have h₃ : (j:ℝ) ≤ (reserve k + b : ℕ) := Nat.cast_le.mpr hj.le
  dsimp only
  field_simp
  nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃)]

noncomputable def rare (b : ℕ) (h : V) (U : Sets) (s : Ks) : ℝ :=
  if countFree k h U s < reserve k + b then 1 else 0

theorem rare_mean {b : ℕ} (h : V) (U : Sets) (he : Enough k b U.card) :
    (𝔼 s, rare k b h U s) ≤ Half := by
  let x := ((U.card:ℝ) - 2 * (reserve k + b : ℕ)) / U.card
  have ht : (2:ℝ)^k ≤ Real.exp k := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),Finset.expect_mul]
  refine le_trans (Finset.expect_le_expect ?_) (tilt_mean k h U x)
  intro s _
  unfold rare tilt
  split
  next hj =>
    rw [one_mul]
    exact ht.trans (Real.exp_le_exp.mpr (exponent k he hj))
  rw [zero_mul]
  exact (Real.exp_pos _).le

/-- A cost depending on the public matrix, subset sum and secret can
be averaged under independent uniform hints before paying the hash error. -/
theorem replace_sum (hk : 4 ≤ k) (f : (Cmat) → (V) → Ks → ℝ)
    (hf : ∀ C y s, |f C y s| ≤ 1) :
    (𝔼 s : Ks, 𝔼 t : Kp, 𝔼 C : (Cmat), f C (binarySubsetSum C t) s) ≤
      Half + 𝔼 C, 𝔼 h : V, 𝔼 s : Ks, f C (h - binaryEmbed s) s := by
  have he (s : Ks) (C : Cmat) : (𝔼 h : V, f C (h - binaryEmbed s) s) =
      𝔼 y, f C y s :=
    Fintype.expect_equiv (Equiv.subRight (binaryEmbed s : V)) _ _ fun _ ↦ rfl
  rw [Finset.expect_comm (s := (Finset.univ : Finset (Cmat)))
    (t := (Finset.univ : Finset (V)))]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset (Cmat)))
    (t := (Finset.univ : Finset Ks))]
  rw [Finset.expect_comm (s := (Finset.univ : Finset (V)))]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset (V)))
    (t := (Finset.univ : Finset (Cmat))),he]
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty Half,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hh := NativePad.uniform_hash k (fun _ ↦ ()) (by
    simp only [Fintype.card_unit,one_mul]
    exact Nat.pow_le_pow_right (by decide) (NativePad.capacity k hk))
    (fun _ C y ↦ f C y s) (fun _ C y ↦ hf C y s) (blank k)
  have hz : (binaryEmbed (blank k) : V) = 0 := by
    funext i
    simp [binaryEmbed,blank]
  simp only [NativePad.hint,hz,add_zero,Finset.expect_const Finset.univ_nonempty] at hh
  exact sub_le_iff_le_add.mp (abs_le.mp hh).2

end

/-! ## Many secret choices in the typical cell -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Half" => (1/2:ℝ)^k
local notation "Budget" => NativeHints.budget k
local notation "Sets" => Finset (Fin (dimension k))
variable {L : Type} [Fintype L]
local notation "Partition" => (Cmat) → (V) → L

/-- A public summary p makes a cell of hints indistinguishable at this
stage. The set of freely adjustable digits may be chosen separately for
every hint, including via earlier answers to adaptive queries. -/
def Leaves (b : ℕ) (p : Partition) :=
  ∀ C h, ∃ U : Sets, Enough k b U.card ∧ ∀ h', same k U h h' → p C h' = p C h

noncomputable def size (p : Partition) (C : Cmat) (y : V) (l : L) :=
  (Finset.univ.filter fun s : Ks ↦ p C (y + binaryEmbed s) = l).card

noncomputable def large (b : ℕ) (p : Partition) (C : Cmat) (y : V) :=
  Finset.univ.filter fun l ↦ 2^(reserve k + b) ≤ size k p C y l

noncomputable def lost (b : ℕ) (p : Partition) (C : Cmat) (y : V) (s : Ks) : ℝ :=
  if p C (y + binaryEmbed s) ∈ large k b p C y then 0 else 1

theorem large_card (b : ℕ) (p : Partition) (C : Cmat) (y : V) :
    (large k b p C y).card * 2^b ≤ Budget := by
  let f := fun s : Ks ↦ p C (y + binaryEmbed s)
  have hs : (∑ l, size k p C y l) = 2^N := by
    have he := Finset.sum_fiberwise Finset.univ f (fun _ ↦ (1:ℕ))
    simpa [size,f,Bits] using he
  have h : (large k b p C y).card * 2^(reserve k + b) ≤ 2^N := calc
    _ = ∑ _l ∈ large k b p C y, 2^(reserve k + b) := by simp
    _ ≤ ∑ l ∈ large k b p C y, size k p C y l := Finset.sum_le_sum fun _ hl ↦
      (Finset.mem_filter.mp hl).2
    _ ≤ ∑ l, size k p C y l := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2^N := hs
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(reserve k))
  rw [mul_assoc,← pow_add,add_comm b]
  refine h.trans ?_
  rw [NativeHints.budget,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold HelperEntropy.remaining reserve
  omega

omit [Fintype L] in
theorem size_ge (p : Partition) (C : Cmat) (y : V) (s : Ks) (U : Sets)
    (hu : ∀ h', same k U (y + binaryEmbed s) h' → p C h' = p C (y + binaryEmbed s)) :
    2^(free k U y).card ≤ size k p C y (p C (y + binaryEmbed s)) := by
  let A := free k U y
  have he : (Finset.univ.image (NativeDouble.vary k A s)).card = 2^A.card := by
    rw [Finset.card_image_of_injective _ (NativeDouble.vary_injective k A s)]
    simp
  rw [← show (Finset.univ.image (NativeDouble.vary k A s)).card = 2^(free k U y).card from he]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu _ (NativeDouble.varies k U y s e)⟩

theorem lost_mean {b : ℕ} (p : Partition) (hp : Leaves k b p) (C : Cmat) (h : V) :
    (𝔼 s : Ks, lost k b p C (h - binaryEmbed s) s) ≤ Half := by
  obtain ⟨U,he,hu⟩ := hp C h
  refine le_trans (Finset.expect_le_expect ?_) (rare_mean k h U he)
  intro s _
  unfold lost rare
  split
  · split <;> norm_num
  next hl =>
    rw [ite_eq_left]
    by_contra! hs
    apply hl
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(Nat.pow_le_pow_right (by decide) hs).trans ?_⟩
    apply size_ge k p C (h - binaryEmbed s) s U
    simpa only [sub_add_cancel] using hu

theorem lost_bound (hk : 4 ≤ k) {b : ℕ} (p : Partition) (hp : Leaves k b p) :
    (𝔼 s : Ks, 𝔼 t : Kp, 𝔼 C : (Cmat), lost k b p C (binarySubsetSum C t) s) ≤ Half + Half := by
  refine (replace_sum k hk _ ?_).trans (add_le_add le_rfl ?_)
  · intro C y s
    unfold lost
    split <;> norm_num
  exact Finset.expect_le Finset.univ_nonempty fun C _ ↦ Finset.expect_le
    Finset.univ_nonempty fun h _ ↦ lost_mean k p hp C h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
