import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleBound

/-! # One omitted low bit at each of a small number of hint positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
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

open NativePad (base depth length Sample Test Fits Efficient markBatch masked hint input encode
  slice offset test trial transform error convert given missing rate overhead)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split)
open NativeBias (uniform_average iid_average)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "D" => base k
local notation "R" => ZMod (base k)
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Budget" => NativeHints.budget k

open LeftoverHash (binarySubsetSum)
open NativeHints (reserve record labels_fit)
local notation "Half" => (1/2:ℝ)^k

theorem even_base : D % 2 = 0 := by
  have hp : 0 < 2*scale k := by unfold scale; positivity
  exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : 2*scale k ≠ 0))

theorem odd_add (a : R) : (a+1).val % 2 = 1 - a.val % 2 := by
  have he : 2 ∣ D := Nat.dvd_of_mod_eq_zero (even_base k)
  have hD : 1 < D := by
    have hh := even_base k
    have := NeZero.pos D
    omega
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ he,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hD]
  omega

theorem even_pair (a : R) (ha : a.val % 2 = 0) :
    (a+1).val / 2 = a.val / 2 := by
  have hD : 1 < D := by
    have := even_base k
    have := NeZero.pos D
    omega
  have he := even_base k
  have ht := a.val_lt
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hD,Nat.mod_eq_of_lt (by omega)]
  omega

def free (U : Finset (Fin N)) (y : Vec) :=
  U.filter fun i ↦ (y i).val % 2 = 0

noncomputable def factor (z : R) : ℝ := if z.val % 2 = 0 then 1/2 else 1

theorem factor_shift (z : R) : factor k z + factor k (z-1) = 3/2 := by
  have h := odd_add k (z-1)
  rw [sub_add_cancel] at h
  simp only [factor,h]
  split_ifs <;> first | omega | norm_num

theorem prod_mean {I A : Type} [DecidableEq I] [Fintype I] [Fintype A] (f : I → A → ℝ) :
    (𝔼 y : I → A, ∏ i, f i (y i)) = ∏ i, 𝔼 z, f i z := by
  rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f]
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

theorem free_mean (U : Finset (Fin N)) (h : Vec) :
    (𝔼 s : Ks, (1/2:ℝ)^(free k U (h - binaryEmbed s)).card) = (3/4:ℝ)^U.card := by
  let f := fun i (z : Bool) ↦ if i ∈ U then factor k (h i - if z then 1 else 0) else (1:ℝ)
  have hp (s : Ks) : (1/2:ℝ)^(free k U (h - binaryEmbed s)).card = ∏ i, f i (s i) := by
    simp only [f,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      factor,free,Pi.sub_apply,binaryEmbed,Finset.prod_const]
    congr 2
  simp_rw [hp]
  refine (prod_mean f).trans ?_
  have he (i) : (𝔼 z, f i z) = if i ∈ U then (3/4:ℝ) else 1 := by
    by_cases hi : i ∈ U
    · simp only [f,ite_eq_left hi,Fintype.expect_eq_sum_div_card,Fintype.card_bool,
        Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sub_zero,Nat.cast_ofNat]
      linarith [factor_shift k (h i)]
    simp [f,hi]
  simp only [he,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_const]

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Budget" => NativeHints.budget k

open LeftoverHash (binarySubsetSum)
open NativeHints (reserve record labels_fit)
local notation "Half" => (1/2:ℝ)^k

/-- The selected words keep their full quotient by two. Every other
word, every hash coefficient and every bit of the batch stays public. -/
def same (U : Finset (Fin N)) (h h' : Vec) :=
  ∀ i, if i ∈ U then (h i).val / 2 = (h' i).val / 2 else h i = h' i

noncomputable def label (F : Test k) (C : Cmat) (h : Vec) (X : Obs) :=
  Pr[= true | F (X,C,h)].toReal

def Covers (F : Test k) (C : Cmat) (h : Vec) (U : Finset (Fin N)) :=
  ∀ h', same k U h h' → label k F C h' = label k F C h

def Omits (F : Test k) := ∀ C h, ∃ U : Finset (Fin N), 3*(reserve k + k) ≤ U.card ∧ Covers k F C h U

def vary (U : Finset (Fin N)) (s : Ks) (e : (↥U → Bool)) : Ks :=
  fun i ↦ if h : i ∈ U then e ⟨i,h⟩ else s i

theorem vary_injective (U : Finset (Fin N)) (s : Ks) :
    Function.Injective (vary k U s) := by
  intro a b hab
  funext i
  simpa only [vary,dite_eq_left i.property] using congrFun hab i.val

theorem varies (U : Finset (Fin N)) (y : Vec) (s : Ks) (e : (↥(free k U y) → Bool)) :
    same k U (y + binaryEmbed s) (y + binaryEmbed (vary k (free k U y) s e)) := by
  intro i
  by_cases hi : i ∈ free k U y
  · obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hi
    rw [ite_eq_left hu,Pi.add_apply,Pi.add_apply]
    simp only [binaryEmbed]
    split_ifs <;> simp only [add_zero,even_pair k (y i) hv]
  simp only [Pi.add_apply,binaryEmbed,vary,dite_eq_right hi]
  split <;> trivial

noncomputable def tags (F : Test k) (C : Cmat) (y : Vec) (s : Ks) :=
  label k F C (y + binaryEmbed s)

theorem many (F : Test k) (C : Cmat) (y : Vec) (s : Ks) (U : Finset (Fin N))
    (h : Covers k F C (y + binaryEmbed s) U) :
    2^(free k U y).card ≤ (Finset.univ.filter
      (fun x ↦ tags k F C y x = tags k F C y s)).card := by
  let A := free k U y
  have he : (Finset.univ.image (vary k A s)).card = 2^A.card := by
    rw [Finset.card_image_of_injective _ (vary_injective k A s)]
    simp
  rw [← show (Finset.univ.image (vary k A s)).card = 2^(free k U y).card from he]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ (varies k U y s e)⟩

theorem slots {L : Type} [DecidableEq L] (f : Ks → L) :
    ((Finset.univ.image f).card : ℝ) =
      ∑ s, 1 / ((Finset.univ.filter (fun x ↦ f x = f s)).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f)
    (g := f) (fun _ hx ↦ Finset.mem_image_of_mem f hx)]
  let S := Finset.univ.image f
  have he : (S.card : ℝ) = ∑ _y ∈ S, (1:ℝ) := by simp
  rw [show ((Finset.univ.image f).card : ℝ) = ∑ _y ∈ S, (1:ℝ) from he]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  let A := Finset.univ.filter (fun x ↦ f x = y)
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩))
  calc
    (1:ℝ) = ∑ _x ∈ A, 1 / (A.card : ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_self hp.ne']
    _ = _ := Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

end

/-! ## How many distinct tests remain after fixing the auxiliary string -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Budget" => NativeHints.budget k

open LeftoverHash (binarySubsetSum)
open NativeHints (reserve record labels_fit)
local notation "Half" => (1/2:ℝ)^k

local notation "cap" => reserve k

noncomputable def palette (F : Test k) (C : Cmat) (y : Vec) :=
  Finset.univ.image (tags k F C y)

noncomputable def bad (F : Test k) (C : Cmat) (y : Vec) : ℝ :=
  if Budget < (palette k F C y).card then 1 else 0

theorem bad_bounded (F : Test k) (C : Cmat) (y : Vec) : |bad k F C y| ≤ 1 := by
  unfold bad
  split <;> norm_num

theorem reserve_le :
    (1/2:ℝ)^cap * Fintype.card (Bits N) ≤ (Budget:ℝ) := by
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  norm_cast
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,NativeHints.budget,
    ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold HelperEntropy.remaining NativeHints.reserve
  omega

theorem bad_le (F : Test k) (C : Cmat) (U : (Vec) → Finset (Fin N))
    (hu : ∀ h, Covers k F C h (U h)) (y : Vec) :
    bad k F C y * (1/2:ℝ)^cap ≤
      𝔼 s : Ks, (1/2:ℝ)^(free k (U (y + binaryEmbed s)) y).card := by
  rw [Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity)]
  unfold bad
  split
  next hb =>
    rw [one_mul]
    refine (reserve_le k).trans ((Nat.cast_le.mpr hb.le).trans ?_)
    rw [palette,slots]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have he := many k F C y s _ (hu (y + binaryEmbed s))
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)
  rw [zero_mul,zero_mul]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem few_bad (F : Test k) (ho : Omits k F) (C : Cmat) :
    (𝔼 y, bad k F C y) ≤ Half := by
  choose U hu hc using ho C
  have ht := Finset.expect_le_expect (s := Finset.univ) fun y _ ↦ bad_le k F C U hc y
  rw [← Finset.expect_mul,Finset.expect_comm (s := (Finset.univ : Finset (Vec)))] at ht
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (1/2)^cap)
  refine ht.trans ?_
  have he (s : Ks) :
      (𝔼 y : Vec, (1/2:ℝ)^(free k (U (y + binaryEmbed s)) y).card) =
        𝔼 h : Vec, (1/2:ℝ)^(free k (U h) (h - binaryEmbed s)).card := by
    refine Fintype.expect_equiv (Equiv.addRight (binaryEmbed s : Vec)) _ _ fun y ↦ ?_
    simp
  simp_rw [he]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun h _ ↦ ?_
  rw [free_mean]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hu h)).trans ?_
  rw [pow_mul,mul_comm Half,← pow_add]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem few_hash (hk : 4 ≤ k) (F : Test k) (ho : Omits k F) :
    (𝔼 t : Kp, 𝔼 C : (Cmat), bad k F C (binarySubsetSum C t)) ≤ Half + Half := by
  have h := NativePad.uniform_hash k (fun _ ↦ ()) (by
    simp only [Fintype.card_unit,one_mul]
    exact Nat.pow_le_pow_right (by decide) (NativePad.capacity k hk))
    (fun _ ↦ bad k F) (fun _ ↦ bad_bounded k F) (blank k)
  have he : (binaryEmbed (blank k) : Vec) = 0 := by
    funext i
    simp [binaryEmbed,blank]
  simp only [NativePad.hint,he,add_zero,Finset.expect_const Finset.univ_nonempty] at h
  exact (sub_le_iff_le_add.mp (abs_le.mp h).2).trans
    (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty fun C _ ↦ few_bad k F ho C))

end

/-! ## Low rank outside a small exceptional set of pairs -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Kp" => Bits (length k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Budget" => NativeHints.budget k

open LeftoverHash (binarySubsetSum)
open NativeHints (reserve record labels_fit)
local notation "Half" => (1/2:ℝ)^k

open NativeProtocol (Approx pull_rank)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "Pairs" => Bits (length k) × (Cmat)

noncomputable def localScore (F : Test k) (t : Kp) (C : Cmat) : Scores :=
  fun X s ↦ response k F X t C (hint k C t s) - 𝔼 h, response k F X t C h

theorem local_bound (F : Test k) (t : Kp) (C : Cmat) (X : Obs) (s : Ks) :
    |localScore k F t C X s| ≤ 1 := by
  have hp (h) : 0 ≤ response k F X t C h := ENNReal.toReal_nonneg
  have hu (h) := (abs_le.mp (response_bound k F X t C h)).2
  have h0 := Finset.expect_nonneg (s := Finset.univ) fun h _ ↦ hp h
  have h1 := Finset.expect_le Finset.univ_nonempty fun h _ ↦ hu h
  rw [localScore,abs_le]
  constructor <;> linarith [hp (hint k C t s),hu (hint k C t s)]

theorem local_rank (F : Test k) (t : Kp) (C : Cmat) :
    (Matrix.of (localScore k F t C)).rank ≤ (palette k F C (binarySubsetSum C t)).card := by
  let L := palette k F C (binarySubsetSum C t)
  let z : Ks → ↥L := fun s ↦ ⟨tags k F C (binarySubsetSum C t) s,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let B := fun (X : Obs) (f : ↥L) ↦
    f.val (X+markBatch k (masked k t)) - 𝔼 h, response k F X t C h
  refine (pull_rank B id z).trans ?_
  exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe L)

noncomputable def clipped (F : Test k) (p : Pairs) : Scores :=
  if Budget < (palette k F p.2 (binarySubsetSum p.2 p.1)).card then 0
  else localScore k F p.1 p.2

theorem clipped_rank (F : Test k) (p : Pairs) :
    (Matrix.of (clipped k F p)).rank ≤ Budget := by
  unfold clipped
  split
  · exact zero_rank _
  next h => exact (local_rank k F _ _).trans (Nat.le_of_not_lt h)

theorem clipped_bound (F : Test k) (p : Pairs) (X : Obs) (s : Ks) :
    |clipped k F p X s| ≤ 1 := by
  unfold clipped
  split
  · simp
  exact local_bound k F _ _ X s

theorem clipped_error (F : Test k) (t : Kp) (C : Cmat) (X : Obs) (s : Ks) :
    |localScore k F t C X s - clipped k F (t,C) X s| ≤ bad k F C (binarySubsetSum C t) := by
  simp only [bad,clipped]
  split
  · simpa only [Pi.zero_apply,sub_zero] using local_bound k F t C X s
  simp

theorem approximate (hk : 4 ≤ k) (F : Test k) (ho : Omits k F) :
    Approx (centered k F) Budget (Half + Half) := by
  let p := fun _ : Pairs ↦ 1 / (Fintype.card (Pairs) : ℝ)
  refine ⟨Pairs,inferInstance,p,clipped k F,fun _ ↦ by unfold p; positivity,?_,
    clipped_rank k F,clipped_bound k F,?_⟩
  · simp only [p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
    exact div_self (by positivity)
  intro X s
  have ht : (∑ i, p i * clipped k F i X s) = 𝔼 i, clipped k F i X s := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold p
    rw [← Finset.mul_sum,one_div,div_eq_inv_mul]
  have hm : centered k F X s = 𝔼 t, 𝔼 C, localScore k F t C X s := by
    simp only [centered,table,marginal,localScore,Finset.expect_sub_distrib]
  rw [ht,NativePad.avg_prod (X := Kp) (Y := (Cmat)),hm]
  refine le_trans ?_ (few_hash k hk F ho)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun C _ ↦
    clipped_error k F t C X s)

theorem omitted_secure (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (ho : ∀ᶠ i in atTop, Omits i (F i)) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i id) (F i) - score ($ᵗ (NativePad.Sample i)) (F i)|) := by
  apply split_secure hl P F hf _ (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 4,ho] with i hi hh
  exact splits_approx i _ (approximate i hi _ hh)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
