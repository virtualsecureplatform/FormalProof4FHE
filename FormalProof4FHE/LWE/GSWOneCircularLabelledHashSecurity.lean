import FormalProof4FHE.LWE.GSWOneCircularLabelledHashBound

/-! # Extracting a uniform vector over a power-of-two modulus with a disclosed label -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LabelledHash
open RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)

/-! ## Counting common low digits of coefficient words -/

section

abbrev Coins (m p : ℕ) := Fin m → Fin (2 ^ p)

variable {m p j u r k : ℕ}
local notation "Words" => Coins m p

def Agree (j : ℕ) (x y : Words) :=
  ∀ i, (x i).val % 2^j = (y i).val % 2^j

theorem last (x y : Words) : Agree p x y ↔ x = y := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt (x i).isLt,Nat.mod_eq_of_lt (y i).isLt] using h i
  rintro rfl _
  rfl

theorem pivot {x y : Words} (h : x ≠ y) :
    ∃ j < p, Agree j x y ∧ ∃ i, (x i).val % 2^(j+1) ≠ (y i).val % 2^(j+1) := by
  have hf : ¬Agree p x y := mt (last x y).mp h
  have ht : ∃ j, ¬Agree j x y := ⟨p,hf⟩
  have hm := Nat.find_min' ht hf
  have hn := Nat.find_spec ht
  have hz : Nat.find ht ≠ 0 := by
    intro e
    rw [e] at hn
    exact hn (fun _ ↦ by simp [Nat.mod_one])
  refine ⟨Nat.find ht - 1,by omega,?_,?_⟩
  · exact by_contra fun e ↦ (show Nat.find ht ≤ Nat.find ht - 1 from Nat.find_min' ht e).not_gt
      (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ht)]
  exact not_forall.mp hn

theorem count (x : Words) (hj : j ≤ p) :
    Fintype.card {y : Words // Agree j x y} ≤ (2 ^ (p-j)) ^ m := by
  let shift : {y : Words // Agree j x y} → Coins m (p-j) := fun y i ↦
    ⟨(y.val i).val / 2^j,(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      rw [← pow_add,Nat.sub_add_cancel hj]
      exact (y.val i).isLt)⟩
  have hi : Function.Injective shift := by
    intro y z e
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hd : (y.val i).val / 2^j = (z.val i).val / 2^j :=
      congrArg Fin.val (congrFun e i)
    calc
      _ = _ := (Nat.mod_add_div (y.val i).val (2^j)).symm
      _ = _ := by rw [← y.property i,z.property i,hd,Nat.mod_add_div]
  simpa only [Coins,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective shift hi

theorem chance (x : Words) (hj : j ≤ p) :
    (𝔼 y, if Agree j x y then (1:ℝ) else 0) ≤ 1 / (2:ℝ)^(j*m) := by
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,← Fintype.card_subtype]
  have h := count x hj
  rw [← pow_mul] at h
  simp only [Coins,Fintype.card_fun,Fintype.card_fin,← pow_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show
    (Fintype.card {y : Words // Agree j x y} : ℝ) ≤ 2 ^ ((p-j)*m) by exact_mod_cast h)
    (by positivity))
  rw [← pow_add,← Nat.add_mul,Nat.sub_add_cancel hj]

noncomputable def fee (r w : ℕ) (x y : Words) : ℝ :=
  (2:ℝ)^(w*r) * (if Agree p x y then 1 else 0) +
  ∑ j ∈ Finset.range p, (2:ℝ)^((j+1)*r) * (if Agree (j+1) x y then 1 else 0)

theorem fee_nonneg (r w : ℕ) (x y : Words) : 0 ≤ fee r w x y := by
  unfold fee
  positivity

theorem charge {v : ℕ} (x : Words) (hj : j ≤ p) (hb : v + u ≤ j*m) :
    (𝔼 y, (2:ℝ)^v * (if Agree j x y then 1 else 0)) ≤ 1 / (2:ℝ)^u := by
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (chance x hj) (by positivity : 0 ≤ (2:ℝ)^v)).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hb

theorem fee_avg {w : ℕ} (hr : r + u ≤ m) (hm : w*r + u ≤ p*m) :
    (𝔼 x : Words, 𝔼 y, fee r w x y) ≤ (p + 1:ℝ) / (2:ℝ)^u := by
  refine le_trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Words)) _).le
  refine Finset.expect_le_expect fun x _ ↦ ?_
  simp only [fee, Finset.expect_add_distrib,Finset.expect_sum_comm]
  rw [add_comm (p:ℝ),add_div]
  refine add_le_add (charge x (le_refl p) hm) ?_
  have he : (p:ℝ) / 2^u = ∑ _ ∈ Finset.range p, (1:ℝ) / 2^u := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rw [he]
  refine Finset.sum_le_sum fun j hj ↦ charge x (Finset.mem_range.mp hj) ?_
  have h := Nat.mul_le_mul_left (j+1) hr
  rw [Nat.mul_add, Nat.add_mul j 1 u,one_mul] at h
  omega

end

/-! ## Translating a column at the first differing digit -/

section

variable {m p j n r u k : ℕ} {ι X : Type}
local notation "Words" => Coins m p
local notation "Q" => ZMod (modulus k)
local notation "W" => width k
local notation "V" => ι → ZMod (modulus k)
local notation "Small" => ι → Fin (2 ^ (width k - j))
local notation "Fam" => X → Fin m → ι → ZMod (modulus k)

theorem divisor {a b : ℕ} (ha : a < modulus k) (hb : a % 2^(j+1) ≠ b % 2^(j+1)) (hle : b ≤ a) :
    ((a:Q)-b) ∣ (2:Q)^j := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hg : Nat.gcd (a-b) (modulus k) ∣ 2^j := by
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hq ▸ Nat.gcd_dvd_right (a-b) (modulus k) : Nat.gcd (a-b) (modulus k) ∣ 2^W)
    rw [hi]
    apply pow_dvd_pow
    by_contra! h
    have hd : 2^(j+1) ∣ a-b :=
      dvd_trans (pow_dvd_pow 2 h) (hi ▸ Nat.gcd_dvd_left (a-b) (modulus k))
    exact hb ((Nat.modEq_iff_dvd' hle).mpr hd).symm
  obtain ⟨v,hv⟩ := hg
  rw [← Nat.cast_sub hle]
  refine ⟨((a-b:ℕ):Q)⁻¹ * v,?_⟩
  rw [← mul_assoc,ZMod.mul_inv_eq_gcd,ZMod.val_natCast_of_lt ((Nat.sub_le a b).trans_lt ha),
    ← Nat.cast_mul,← hv,Nat.cast_pow,Nat.cast_ofNat]

theorem factor (hp : p ≤ W) {x y : Words} {i : Fin m}
    (hi : (x i).val % 2^(j+1) ≠ (y i).val % 2^(j+1)) :
    ((x i).val - ((y i).val:Q)) ∣ (2:Q)^j := by
  have hb : 2^p ≤ modulus k := by
    rw [show modulus k = 2^W by unfold modulus; rfl]
    exact Nat.pow_le_pow_right (by decide) hp
  rcases le_total (y i).val (x i).val with h|h
  · exact divisor ((x i).isLt.trans_le hb) hi h
  rw [← neg_sub,neg_dvd]
  exact divisor ((y i).isLt.trans_le hb) hi.symm h

def scatter (k j : ℕ) (a : ι → Fin (2^(width k - j))) : ι → ZMod (modulus k) :=
  fun i ↦ (a i).val

theorem separate (hj : j ≤ W) :
    Function.Injective (fun a : Small ↦ (2:Q)^j • scatter k j a) := by
  intro a b e
  funext i
  apply Fin.ext
  have ht (x : Fin (2 ^ (W - j))) : 2^j * x.val < modulus k := by
    have hu := Nat.mul_lt_mul_of_pos_left x.isLt (by positivity : 0 < 2^j)
    rw [← pow_add,Nat.add_sub_of_le hj] at hu
    exact hu.trans_eq (show 2^W = modulus k by unfold modulus; rfl)
  have he (x : Small) : ((2:Q)^j • scatter k j x i).val = 2^j * (x i).val := by
    rw [smul_eq_mul,scatter]
    rw [← Nat.cast_ofNat,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast_of_lt (ht _)]
  have h := congrArg ZMod.val (congrFun e i)
  simp only [Pi.smul_apply,he] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j) h

def hash (A : Fam) (a : X) (x : Words) : V :=
  ∑ i, ((x i).val:Q) • A a i

def Independent (A : Fam) := ∀ i : Fin m, ∀ z : V, ∃ π : Equiv.Perm X,
  ∀ a l, A (π a) l = A a l + if i = l then z else 0

theorem translate {A : Fam} (h : Independent A) (i : Fin m) (z : V) :
    ∃ π : Equiv.Perm X, ∀ a (x : Words),
      hash A (π a) x = hash A a x + ((x i).val:Q) • z := by
  obtain ⟨π,hπ⟩ := h i z
  refine ⟨π,fun a x ↦ ?_⟩
  simp only [hash,hπ,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end

/-! ## A probability bound from translations of one column -/

section

variable {m p j n r u k : ℕ} {ι X : Type} [Fintype ι]
local notation "Words" => Coins m p
local notation "W" => width k
local notation "V" => ι → ZMod (modulus k)
local notation "Small" => ι → Fin (2 ^ (width k - j))

variable [Fintype X] [Nonempty X] {A : X → Fin m → ι → ZMod (modulus k)}
local notation "d" => Fintype.card ι

theorem card_target :
    (Fintype.card V : ℝ) = (2:ℝ)^(W*d) := by
  rw [Fintype.card_fun,ZMod.card,show modulus k = 2^W by unfold modulus; rfl]
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem centered {Y S : Type} [Fintype Y] [Fintype S] [AddCommGroup Y] (g : S → Y)
    (hg : Function.Injective g) (x y : X → Y)
    (ht : ∀ s : S, ∃ π : Equiv.Perm X, ∀ a, x (π a) - y (π a) = x a - y a + g s) :
    (Fintype.card S : ℝ) * ((𝔼 a, kernel (x a) (y a)) + 1) ≤ (Fintype.card Y : ℝ) := by
  have hu (s : S) : (𝔼 a, kernel (x a) (y a)) + 1 =
      (𝔼 a, if x a - y a + g s = 0 then (Fintype.card Y : ℝ) else 0) := by
    obtain ⟨π,hπ⟩ := ht s
    simp only [kernel,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      sub_add_cancel]
    symm
    apply Fintype.expect_equiv π
    intro a
    rw [← hπ,sub_eq_zero]
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  conv_lhs =>
    arg 2
    ext s
    rw [hu s]
  rw [← Finset.expect_sum_comm]
  refine le_trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := X)) _).le
  refine Finset.expect_le_expect fun a _ ↦ ?_
  by_cases h : ∃ s, x a - y a + g s = 0
  · obtain ⟨t,ht⟩ := h
    rw [Finset.sum_eq_single t]
    · rw [ite_eq_left ht]
    · intro s _ e
      exact ite_eq_right (fun he ↦ e (hg (add_left_cancel (he.trans ht.symm))))
    simp
  push Not at h
  simp [h]

theorem spread (ha : Independent A) (hp : p ≤ W) (hj : j < p)
    {x y : Words} {i : Fin m} (hi : (x i).val % 2^(j+1) ≠ (y i).val % 2^(j+1)) :
    (𝔼 a, kernel (hash A a x) (hash A a y)) + 1 ≤ (2:ℝ)^(j*d) := by
  obtain ⟨z,hz⟩ := factor hp hi
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (Fintype.card Small:ℝ))
  have hjw := hj.le.trans hp
  have hc : (Fintype.card Small:ℝ) * 2^(j*d) = (Fintype.card V : ℝ) := by
    rw [card_target,Fintype.card_fun,Fintype.card_fin]
    simp only [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add,← Nat.add_mul,
      Nat.sub_add_cancel hjw]
  rw [hc]
  apply centered _ (separate hjw)
  intro s
  obtain ⟨π,hπ⟩ := translate (p := p) ha i (z • scatter k j s)
  refine ⟨π,fun a ↦ ?_⟩
  rw [hπ,hπ,add_sub_add_comm,← sub_smul,smul_smul,← hz]

end

/-! ## Extracting an independent vector with bounded coefficients -/

section

variable {m p j n r u k : ℕ} {ι X : Type} [Fintype ι]
local notation "Words" => Coins m p
local notation "W" => width k
local notation "V" => ι → ZMod (modulus k)

variable [Fintype X] [Nonempty X] {A : X → Fin m → ι → ZMod (modulus k)}
local notation "d" => Fintype.card ι

theorem collision (ha : Independent A) (hp : p ≤ W) (x y : Words) :
    (𝔼 a, kernel (hash A a x) (hash A a y)) ≤ fee d W x y := by
  unfold fee
  by_cases h : x = y
  · subst y
    simp only [kernel,last,ite_true,Finset.expect_const Finset.univ_nonempty,card_target,mul_one]
    exact (sub_le_self _ zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj,hl,i,hi⟩ := pivot h
  have h0 := spread ha hp hj hi
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · simp only [zero_mul,pow_zero] at h0
    exact (show (𝔼 a, kernel (hash A a x) (hash A a y)) ≤ 0 by linarith).trans
      (fee_nonneg d W x y)
  refine (le_add_of_nonneg_right zero_le_one).trans (h0.trans ?_)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hjp : j-1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  refine le_trans ?_ (Finset.single_le_sum (fun l _ ↦ by positivity) hjp)
  rw [Nat.sub_add_cancel hj',ite_eq_left hl,mul_one]

theorem replace {C : Type} [Fintype C] (ha : Independent A) (hp : p ≤ W)
    (hr : d + u ≤ m) (hm : W*d + u ≤ p*m) (f : Words → C) (D : X → C → V → ℝ)
    (hd : ∀ a l y, D a l y ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 a, 𝔼 x, D a (f x) (hash A a x)) - 𝔼 a, 𝔼 x, 𝔼 y, D a (f x) y| ≤
      Real.sqrt ((Fintype.card C : ℝ) * (((p:ℝ)+1) / 2^u)) :=
  (bound (hash A) f D (fee_nonneg _ _) (collision ha hp) hd).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (fee_avg hr hm) (by positivity)))

end

end FormalProof4FHE.LWE.GSWOneCircular.LabelledHash
