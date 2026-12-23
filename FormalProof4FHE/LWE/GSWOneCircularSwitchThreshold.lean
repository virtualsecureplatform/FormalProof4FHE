import FormalProof4FHE.LWE.GSWOneCircularSwitchWinner

/-! # A common response threshold for all hidden blocks and affine phases -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

variable {q n d : ℕ} [NeZero q]

theorem level_bound (F : Bits d → ℝ) (S : Finset (Bits d)) (l R : ℕ)
    (z ε : ℝ) (hf : (𝔼 x, |F x|) ≤ ε)
    (hs : 2^d ≤ 2^l * S.card) (hz : ∀ x ∈ S, |z| ≤ (R:ℝ) * |F x|) :
    |z| ≤ 2^l * (R:ℝ) * ε := by
  have ha : (2:ℝ)^d ≤ 2^l * (S.card:ℝ) := by exact_mod_cast hs
  have hb : (S.card:ℝ) * |z| ≤ (R:ℝ) * ∑ x, |F x| := by
    rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_le_sum hz).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ ↦ by positivity))
  rw [Fintype.expect_eq_sum_div_card] at hf
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] at hf
  have hc := (div_le_iff₀ (by positivity)).mp hf
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
  calc
    _ ≤ 2^l * (S.card:ℝ) * |z| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = 2^l * ((S.card:ℝ) * |z|) := mul_assoc _ _ _
    _ ≤ 2^l * ((R:ℝ) * ∑ x, |F x|) := by gcongr
    _ ≤ 2^l * ((R:ℝ) * (ε * 2^d)) := by gcongr
    _ = _ := by ring

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

noncomputable def test (e : BlockE) (b : Bits (n-d)) (T : Half) (x : Bits d) :=
  response g p χ D (join e Bool (x,b)) (phase g p T x - Restriction.internal e g p x)

open scoped Classical in
noncomputable def hits (R : ℕ) (z : ℝ) (e : BlockE) (b : Bits (n-d)) (T : Half) :=
  Finset.univ.filter fun x ↦ |z| ≤ (R:ℝ) * |test g p χ D e b T x|

def thin (d l R : ℕ) (z : ℝ) :=
  ∀ (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (b : Bits (n-d))
    (T : BatchTranscript (ZMod q) d M),
    2^l * (hits g p χ D R z e b T).card < 2^d

open scoped Classical in
noncomputable def rest (d l R : ℕ) (r : Bits n) :=
  let z := response g p χ D r 0
  if thin g p χ D d l R z then z else 0

theorem pointwise {ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ e : BlockE, Controlled g p e χ D ε) (l R : ℕ) (r : Bits n) :
    |response g p χ D r 0 - rest g p χ D d l R r| ≤ 2^l * (R:ℝ) * ε := by
  simp only [rest]
  split
  · rw [sub_self,abs_zero]; positivity
  next h =>
    rw [sub_zero]
    unfold thin at h
    push Not at h
    obtain ⟨e,b,T,hs⟩ := h
    exact level_bound (test g p χ D e b T) _ l R _ ε
      (exterior_bound g p χ D e (hc e) b T) hs (fun _ hx ↦ (Finset.mem_filter.mp hx).2)

theorem reduction {ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ e : BlockE, Controlled g p e χ D ε) (l R : ℕ) :
    |advantage g n p χ D - (|𝔼 r, rest g p χ D d l R r|)| ≤ 2^l * (R:ℝ) * ε := by
  rw [genuine_gap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun r _ ↦ pointwise g p χ D he hc l R r)

local notation "Body" => Fin M → ZMod q

def star (x : Bits d) (F : Bits d → Body) : Half :=
  let A : Masks q d M := Matrix.of fun i j ↦
    if x i then F (Prediction.toggle i x) j - F x j else F x j - F (Prediction.toggle i x) j
  (A,F x + vecMul (binaryEmbed x) A)

omit [NeZero q] in
theorem center (x : Bits d) (F : Bits d → Body) :
    phase g p (star g p x F) x = F x := by simp [phase,star]

omit [NeZero q] in
theorem adjacent (x : Bits d) (F : Bits d → Body) (i : Fin d) :
    phase g p (star g p x F) (Prediction.toggle i x) = F (Prediction.toggle i x) := by
  let A := (star g p x F).1
  change F x + vecMul (binaryEmbed x) A - vecMul (binaryEmbed (Prediction.toggle i x)) A = _
  rw [add_sub_assoc,← sub_vecMul]
  funext j
  simp only [Pi.add_apply,vecMul,dotProduct]
  rw [Finset.sum_eq_single i]
  · cases hi : x i <;> simp [A,star,binaryEmbed,Prediction.toggle,hi]
  · intro u _ hu
    simp [binaryEmbed,Prediction.toggle,hu]
  simp

def localTable (e : BlockE) (x : Bits d) : Half :=
  star g p x (Restriction.internal e g p)

theorem genuine (e : BlockE) (b : Bits (n-d)) (x y : Bits d)
    (h : y = x ∨ ∃ i, y = Prediction.toggle i x) :
    test g p χ D e b (localTable g p e x) y = response g p χ D (join e Bool (y,b)) 0 := by
  unfold test localTable
  rcases h with rfl | ⟨i,rfl⟩
  · rw [center,sub_self]
  rw [adjacent,sub_self]

variable {l R : ℕ} {r : Bits n}

theorem retained (hr : rest g p χ D d l R r ≠ 0) :
    thin g p χ D d l R (response g p χ D r 0) := by
  by_contra h
  simp [rest,h] at hr

theorem combined (hr : rest g p χ D d l R r ≠ 0) (e : BlockE) (b : Bits (n-d))
    (U : Finset Half) (hU : U.Nonempty) :
    2^l * (U.biUnion (hits g p χ D R (response g p χ D r 0) e b)).card <
      U.card * 2^d := by
  let H := hits g p χ D R (response g p χ D r 0) e b
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_biUnion_le (s := U) (t := H))) ?_
  rw [Finset.mul_sum,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_lt_sum_of_nonempty hU fun T _ ↦ retained g p χ D hr e b T

theorem boundary (hr : rest g p χ D d l R r ≠ 0) (e : BlockE) (b : Bits (n-d))
    (U : Finset Half) {a h : ℕ} (hu : U.card ≤ 2^a) (hl : a + h ≤ l)
    (S : Finset (Bits d)) (hn : S.Nonempty)
    (hs : ∀ x ∈ S, ∃ T ∈ U, |response g p χ D r 0| ≤ (R:ℝ) * |test g p χ D e b T x|) :
    ∃ x ∈ S, h < (Winner.exits S x).card := by
  by_contra! hc
  have hsub : S ⊆ U.biUnion (hits g p χ D R (response g p χ D r 0) e b) := by
    intro x hx
    obtain ⟨T,ht,hx'⟩ := hs x hx
    exact Finset.mem_biUnion.mpr ⟨T,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'⟩⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨T,ht,_⟩ := hs x hx
  apply (combined g p χ D hr e b U ⟨T,ht⟩).not_ge
  calc
    _ ≤ 2^a * (2^h * S.card) := Nat.mul_le_mul hu (Winner.size S ⟨x,hx⟩ h hc)
    _ = 2^(a+h) * S.card := by rw [pow_add,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hl) (Finset.card_le_card hsub)

theorem anchored (e : BlockE) (x : Bits d) (b : Bits (n-d))
    (hr : rest g p χ D d l R (join e Bool (x,b)) ≠ 0) (hR : 1 ≤ R)
    (U : Finset Half) (hu : localTable g p e x ∈ U) {a h : ℕ}
    (hm : U.card ≤ 2^a) (hl : a + h ≤ l) :
    let z := response g p χ D (join e Bool (x,b)) 0
    ∃ y, (∃ T ∈ U, |z| ≤ (R:ℝ) * |test g p χ D e b T y|) ∧
      h < (Finset.univ.filter fun i ↦
        ∀ T ∈ U, (R:ℝ) * |test g p χ D e b T (Prediction.toggle i y)| < |z|).card := by
  classical
  intro z
  let S := Finset.univ.filter fun y ↦ ∃ T ∈ U, |z| ≤ (R:ℝ) * |test g p χ D e b T y|
  have hx : x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,localTable g p e x,hu,?_⟩
    rw [genuine g p χ D e b x x (Or.inl rfl)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hR)
  obtain ⟨y,hy,hc⟩ := boundary g p χ D hr e b U hm hl S ⟨x,hx⟩
    (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
  refine ⟨y,(Finset.mem_filter.mp hy).2,hc.trans_le (Finset.card_le_card ?_)⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun T ht ↦ lt_of_not_ge fun he ↦ ?_⟩
  exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,T,ht,he⟩)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {u : ℕ → ℕ} {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  (c : ℕ) (W : Polynomial ℕ)

noncomputable def target (u : ℕ → ℕ) (k : ℕ) :=
  |𝔼 s, rest (native k) (publicSamples k) (fresh k) (D k) (u k)
    (c * Nat.log 2 (k+1)) (W.eval k) s|

theorem approximation (hl : Hard u) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        target D c W u k|) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  have hn : negligible (fun k ↦ ENNReal.ofReal (max (ε k) 0)) := by
    simpa [ENNReal.ofReal_max] using hε
  refine negligible_of_le ?_ (negligible_polynomial_mul hn ((Polynomial.X + 1)^c * W))
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : 0 ≤ max (ε k) 0 := le_max_right _ _
  refine le_trans (reduction (native k) (publicSamples k) (fresh k) (D k) he
    (d := u k) ?_ (c * Nat.log 2 (k+1)) (W.eval k)) ?_
  · intro e b t
    exact (hc k _ (hd k) e (fun _ ↦ b) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)).trans (le_max_left _ _)
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Nat.cast_mul,Nat.mul_comm c,pow_mul,Nat.cast_pow]
  have hh : (2:ℝ)^Nat.log 2 (k+1) ≤ ((k+1:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  gcongr

theorem circular_iff (hl : Hard u) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D c W u k)) := by
  have h := approximation D c W hl hd
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold
