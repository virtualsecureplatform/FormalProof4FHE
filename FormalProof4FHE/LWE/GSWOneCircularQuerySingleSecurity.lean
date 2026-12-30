import FormalProof4FHE.LWE.GSWOneCircularQueryTransferSecurity

/-! # Full stored security from one prediction on a short uniform mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuerySingle
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open PublicRefresh (row put)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open DigitRound (chop)
open HelperEntropy (high)
open QueryCharacter (small quantum)
open QueryKernel (payment)
open QueryTransfer (query change atRow)

/-! ## A single selected response in a pair of uniform trials -/

section

variable {v : ℕ} [NeZero v]

def switch (g r : ℝ) (y z : ZMod v) : ℝ :=
  if y = 0 then if z = 0 then 0 else g else if z = 0 then r else 0

theorem pair (h g r : ℝ) (T : ZMod v → ℝ) (ht : (𝔼 y, T y) = 0) :
    (v:ℝ) * (𝔼 y, 𝔼 z, payment h (T y) (switch g r y z)) =
      payment h (T 0) g - r^2 - (payment h (T 0) g + payment h (T 0) r) / v := by
  have eq (y z : ZMod v) :
      payment h (T y) (switch g r y z) =
        (if y = 0 then payment h (T y) g else 0) +
        (if z = 0 then payment h (T y) r else 0) -
        (if y = 0 then if z = 0 then payment h (T y) g + payment h (T y) r else 0 else 0) := by
    by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> simp [switch,hy,hz,payment]
  have hv : (v:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne v
  have hz : (∑ y, T y) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,div_eq_zero_iff] at ht
    exact ht.resolve_right hv
  have he : (∑ y, payment h (T y) r) = -(v:ℝ) * r^2 := by
    simp only [payment,sum_sub_distrib,← mul_sum,← sum_mul,hz,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul]
    ring
  simp only [eq,Fintype.expect_eq_sum_div_card,ZMod.card,sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true,← sum_div,he,
    sum_ite_irrel,mul_ite,mul_zero]
  field_simp
  ring

local notation "mag" => LatticeCrypto.centeredRepr

/-- The two diagonal terms together can only decrease the score, including at a half turn. -/
theorem sign_pair {q : ℕ} [NeZero q] {H a : ℝ} (hp : 2*|H| ≤ (q:ℝ))
    (ha : |a| ≤ 1) (x : ZMod q) :
    (mag (-x):ℝ)^2 = (mag x:ℝ)^2 ∧
    payment H a (mag x) + payment H a (mag (-x)) ≤ 0 := by
  have cast (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have en : |(mag (-x):ℝ)| = |(mag x:ℝ)| := by
    rw [← cast,← cast,LatticeCrypto.centeredRepr_natAbs_neg]
  have e : (mag (-x):ℝ)^2 = (mag x:ℝ)^2 := by rw [← sq_abs,en,sq_abs]
  refine ⟨e,?_⟩
  unfold payment
  rw [e]
  by_cases hz : mag x + mag (-x) = 0
  · have hz' : (mag x:ℝ) + (mag (-x):ℝ) = 0 := by exact_mod_cast hz
    rw [show (mag (-x):ℝ) = -(mag x:ℝ) by linarith]
    nlinarith [sq_nonneg (mag x:ℝ)]
  have hd : (q:ℤ) ∣ mag x + mag (-x) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,
      ← LatticeCrypto.centeredRepr_intCast,← LatticeCrypto.centeredRepr_intCast,add_neg_cancel]
  have hq : q ≤ (mag x + mag (-x)).natAbs := by
    by_contra! h
    exact hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h))
  have ht : 2*|H| ≤ |(mag x:ℝ)| + |(mag (-x):ℝ)| := by
    apply hp.trans
    rw [← cast,← cast]
    exact_mod_cast hq.trans (Int.natAbs_add_le _ _)
  rw [en] at ht
  have hh : |H| * |a| ≤ |(mag x:ℝ)| :=
    (mul_le_of_le_one_right (abs_nonneg _) ha).trans (by linarith)
  have lim (j : ℝ) (hj : |j| = |(mag x:ℝ)|) : H * (a*j) ≤ (mag x:ℝ)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,hj,← mul_assoc,← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  linarith [lim _ en,lim _ rfl]

theorem lower {q : ℕ} [NeZero q] {H : ℝ} (hp : 2*|H| ≤ (q:ℝ))
    (T : ZMod v → ℝ) (ht : LevelUniform.Centered T) (x : ZMod q) :
    2 * payment (H/2) (T 0) (mag x) ≤
      (v:ℝ) * (𝔼 y, 𝔼 z, payment H (T y) (switch (mag x) (mag (-x)) y z)) := by
  obtain ⟨he,hs⟩ := sign_pair hp (ht.bounded 0) x
  rw [pair _ _ _ T ht.zero,he]
  have hh := div_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg (α := ℝ) v)
  unfold payment at *
  linarith

end

/-! ## Testing a masked inner product using one response -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "φ" => BinaryGate.phase k
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "r₀" => rounds k
local notation "Mask" => Fin (aux k) → ZMod (QueryCharacter.small k)
local notation "Q" => ZMod (QueryCharacter.small k)
local notation "K₀" => ((k+1:ℕ):ℝ)
local notation "dir" b:arg => (b/((k+1:ℕ):ℂ))

def gated (V : Map) (c : Col) : Map :=
  fun X ↦ if (row k c X).2 = 0 then V X else 0

theorem gate (V : Map) (c : Col) (X : Tr) (A : Mask) (y : Q) :
    gated k V c (put k c X (query k A y)) =
      if y = 0 then V (put k c X (query k A 0)) else 0 := by
  rw [gated,PublicRefresh.read]
  have he : (query k A y).2 = 0 ↔ y = 0 := by
    change high (QueryCharacter.split k) y = 0 ↔ y = 0
    refine ⟨fun h ↦ ?_,fun h ↦ by rw [h,map_zero]⟩
    have hh := DigitRound.chop_join (QueryCharacter.split k) (0:ZMod (quantum k)) y
    rw [h,ZMod.val_zero,Nat.cast_zero,add_zero] at hh
    exact hh.symm.trans (by simp [chop])
  simp only [he]
  by_cases hy : y = 0 <;> simp [hy]

theorem selected (V : Map) (c : Col) (s : Ks) (X : Tr) (A : Mask) (y y' : Q) :
    change k (gated k V c) c s X A y y' =
      let x := φ s (V (put k c X (query k A 0)))
      switch (mag x) (mag (-x)) y y' := by
  have h0 : φ s 0 = 0 := by simp [BinaryGate.phase]
  have hm : mag (0:R) = 0 := by
    have hi := centeredRepr_intCast_natAbs_le (q := p) 0
    rw [Int.cast_zero] at hi
    omega
  simp only [change,LevelUniform.value,gate]
  by_cases hy : y = 0 <;> by_cases hz : y' = 0 <;> simp [switch,hy,hz,h0,hm]

variable (z : ℕ)

/-- The decrease in mean square loss measured against a prediction of zero. -/
noncomputable def score (b : ℂ) (A : Mask) (s : Ks) (Y : Row) :=
  payment (Amt z/(4*K₀)) (QueryCharacter.test b (-(binaryEmbed s ⬝ᵥ A))) (mag (φ s Y))

noncomputable def mean (V : Map) (c : Col) (b : ℂ) (A : Mask) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦
    score k z b A s (V (put k c X (query k A 0)))

theorem compare (hr : 16 ≤ r₀) (V : Map) (c : Col) {b : ℂ} (hb : ‖b‖ ≤ 1)
    (s : Ks) (X : Tr) (A : Mask) :
    2 * score k z b A s (V (put k c X (query k A 0))) ≤
      (small k:ℝ) * (𝔼 y : Q, 𝔼 y' : Q, payment (Amt z/2)
        (QueryCharacter.test (dir b) (y-binaryEmbed s ⬝ᵥ A))
        (change k (gated k V c) c s X A y y')) := by
  have hh : 2 * |Amt z/2| ≤ p₀ := by
    rw [abs_of_nonneg (by positivity),mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    rw [show p = 2^w by unfold modulus; rfl]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le w (6*z))
  have hβ : ‖dir b‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact hb.trans (by norm_cast; omega)
  have hv : 1 < small k := by have := (QueryCharacter.bounds k hr).1; omega
  have hc := QueryCharacter.centered hv hβ
  let a : Q := binaryEmbed s ⬝ᵥ A
  have ht : LevelUniform.Centered (fun y : Q ↦ QueryCharacter.test (dir b) (y-a)) := by
    refine ⟨?_,fun y ↦ hc.bounded _⟩
    exact (Fintype.expect_equiv (Equiv.subRight a) _ _ (fun _ ↦ rfl)).trans hc.zero
  simp only [selected]
  refine le_trans ?_ (lower hh _ ht (φ s (V (put k c X (query k A 0)))))
  rw [zero_sub]
  have he : QueryCharacter.test (dir b) (-a) = QueryCharacter.test b (-a) / K₀ := by
    rw [QueryCharacter.test,QueryCharacter.test,div_mul_eq_mul_div,Complex.div_natCast_re]
  rw [he]
  unfold score payment a
  apply le_of_eq
  ring

theorem lift_average (hr : 16 ≤ r₀) (V : Map) (c : Col) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    2 * (𝔼 A, mean k z V c b A) ≤
      (small k:ℝ) * QueryTransfer.average k z (gated k V c) c (dir b) := by
  simp only [mean,QueryTransfer.average]
  rw [expect_comm,mul_expect,mul_expect]
  refine expect_le_expect fun s _ ↦ ?_
  rw [← AverageRefresh.exchange]
  simp only [expectation,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  rw [mul_left_comm,mul_left_comm (small k:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [atRow,mul_expect,mul_expect]
  exact expect_le_expect fun A _ ↦ compare k z hr V c hb s X A

end

/-! ## Word equality and masking by a binary circuit -/

section

variable {X : Type} {q w m l : ℕ} {S : Signals X}
local notation "Bit" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

theorem digit_cost {f : X → ZMod q} (hf : Has S w f m) (i : Fin w) :
    Builds S {fun x ↦ (Bit w (f x)).getLsbD i.val} m := by
  have h : Builds (bitsOf w f) {fun x ↦ (Bit w (f x)).getLsbD i.val} 0 :=
    .wires (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)
  exact (hf.series h).budget (by omega)

theorem equal (hq : q = 2^w) {f g : X → ZMod q} (hf : Has S w f m) (hg : Has S w g l) :
    Builds S {fun x ↦ decide (f x = g x)} (w*(m+l+1+1)+1) := by
  let P (i : Fin w) (x : X) :=
    (Bit w (f x)).getLsbD i.val ≠ (Bit w (g x)).getLsbD i.val
  have he (x : X) : decide (f x = g x) = !decide (∃ i, P i x) := by
    have hi : (f x = g x) ↔ ¬ (∃ i, P i x) := by
      simp only [P,not_exists,not_not]
      exact ⟨fun h i ↦ by rw [h],word_ext hq⟩
    rw [Bool.eq_iff_iff]
    simp [hi]
  have ht (i : Fin w) : Builds S {fun x ↦ decide (P i x)} (m+l+1) :=
    combine (digit_cost hf i) (digit_cost hg i) (fun a b ↦ decide (a ≠ b))
  simp only [he]
  have hu := combine (table_or P ht) (Builds.constant S false) (fun a _ ↦ !a)
  rw [Fintype.card_fin,add_zero] at hu
  convert hu using 2
  funext x
  congr 2

theorem filter_word {f : X → ZMod q} (hf : Has S w f m)
    {P : X → Prop} [∀ x, Decidable (P x)] (hp : Builds S {fun x ↦ decide (P x)} l) :
    Has S w (fun x ↦ if P x then f x else 0) (w*(l+m+1)) := by
  have he (i : Fin w) (x : X) :
      (Bit w (if P x then f x else (0:ZMod q))).getLsbD i.val =
        (decide (P x) && (Bit w (f x)).getLsbD i.val) := by
    by_cases h : P x <;> simp [h,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word]
  unfold Has
  show Builds S (Set.range fun i : Fin w ↦ fun x ↦
    (Bit w (if P x then f x else (0:ZMod q))).getLsbD i.val) _
  simp only [he]
  simpa only [Fintype.card_fin] using!
    bank _ (fun i : Fin w ↦ combine hp (digit_cost hf i) (· && ·))

end

/-! ## A single phase prediction on a small random mask suffices -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "r₀" => rounds k

noncomputable def work (P : Polynomial ℕ) : Polynomial ℕ :=
  let a := (Polynomial.X+1)^2
  a * (a*2+1+P+1)

theorem build (c : Col) (P : Polynomial ℕ) {V : Map} (hv : Cost k V (P.eval k)) :
    Cost k (gated k V c) ((work P).eval k) := by
  have hq : p = 2^w := by unfold modulus; rfl
  have ht := equal hq (PublicRefresh.read_cost k c).2 (constant 0)
  have hw : w ≤ (k+1)^2 := (IntervalTriangle.widths k).2.2
  have he : w * (w*(0+0+1+1)+1+P.eval k+1) ≤ (work P).eval k := by
    simp only [work,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
    gcongr
    decide
  constructor
  · intro i
    have hh := (filter_word (hv.1 i) ht).budget he
    convert hh using 2
    simp only [gated]
    split <;> rfl
  have hh := (filter_word hv.2 ht).budget he
  convert hh using 2
  simp only [gated]
  split <;> rfl

variable (z : ℕ)

def Better (m l : ℕ) : Prop :=
  ∃ (c : Col) (V : Map) (b : ℂ), Cost k V m ∧ ‖b‖ ≤ 1 ∧
    p₀^2 ≤ (l:ℝ) * (𝔼 A, mean k z V c b A)

noncomputable def lossPoly (P : Polynomial ℕ) := 128*(Polynomial.X+1)*P

theorem sufficient (hr : 16 ≤ r₀) (P D₁ : Polynomial ℕ) (h : Better k z (P.eval k) (D₁.eval k)) :
    QueryTransfer.Better k z ((work P).eval k) ((lossPoly D₁).eval k) := by
  obtain ⟨c,V,b,hv,hb,he⟩ := h
  refine ⟨c,_,b,build k c P hv,hb,?_⟩
  have hd : r₀ ≤ k+1 := (Nat.log_le_self _ _).trans (Nat.log_le_self _ _)
  have hq : small k ≤ 128*(k+1) :=
    (QueryCharacter.bounds k hr).2.trans (Nat.mul_le_mul_left _ hd)
  have ht := mul_le_mul_of_nonneg_left (lift_average k z hr V c hb)
    (Nat.cast_nonneg (α := ℝ) (D₁.eval k))
  rw [mul_left_comm,mul_left_comm (↑(D₁.eval k):ℝ)] at ht
  have hw := he.trans ((le_mul_of_one_le_left
    ((sq_nonneg _).trans he) (by norm_num : (1:ℝ) ≤ 2)).trans ht)
  have hx := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hw)
    (show 0 < (small k:ℝ) by exact_mod_cast (NeZero.pos (small k)))
  rw [lossPoly,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X,Nat.cast_mul,mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hx)

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : QueryTransfer.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨work P,lossPoly Q,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 16)] with k hk hr
  exact sufficient k _ hr P Q hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  QueryTransfer.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.QuerySingle
