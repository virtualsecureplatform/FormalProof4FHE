import FormalProof4FHE.LWE.GSWOneCircularMaskCellCornerBias

/-! # Adaptive changes of the mask coins with bounded squared bias -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.SingleCell.Tilt
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic

section Finite
variable {q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "Edge" => Triangle.Index d
local notation "Tri" => Raw (d.choose 2)
variable (a : ℕ) (G : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)


local notation "Sample" => Bits d × Raw m
local notation "X" => Pair.instanceDraw d m χ

abbrev Policy (q d m : ℕ) := Triangle.Index d → BatchTranscript (ZMod q) d (d.choose 2) →
  Bits d × BatchTranscript (ZMod q) d m → ℝ

variable (b : Policy q d m)

/-- b = 0 is a fair coin. Positive b favors leaving the entry unchanged. -/
noncomputable def play : List Edge → Graph d → Tri → Sample → ℝ
  | [], R, L, x => valueAt a G R L x
  | e :: es, R, L, x =>
    ((1 + b e L x) * play es (R.erase e) L x +
     (1 - b e L x) * play es (R.erase e) (L + cell a e) x) / 2

/-- A bound on the product of 1 + b² along every branch. -/
def Budget : List Edge → Tri → Sample → ℝ → Prop
  | [], _, _, B => 1 ≤ B
  | e :: es, L, x, B =>
    ∃ C : ℝ, 0 ≤ C ∧ (1 + (b e L x)^2) * C ≤ B ∧
      Budget es L x C ∧ Budget es (L + cell a e) x C

omit [NeZero q] in
theorem fixed (ρ : Edge → ℝ) (h : ∀ e L x, (b e L x)^2 ≤ (ρ e)^2)
    (es : List Edge) (L : Tri) (x : Sample) :
    Budget a b es L x ((es.map fun e ↦ 1 + (ρ e)^2).prod) := by
  induction es generalizing L with
  | nil => simp [Budget]
  | cons e es ih =>
    rw [Budget,List.map_cons,List.prod_cons]
    have hp : 0 ≤ (es.map fun e ↦ 1 + (ρ e)^2).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
      positivity
    exact ⟨_,hp,mul_le_mul_of_nonneg_right (add_le_add_right (h e L x) _) hp,ih _,ih _⟩

omit [NeZero q] in
theorem fair_pos (hp : ∀ v x, 0 ≤ G v x) (es : List Edge) (R : Graph d) (L : Tri)
    (x : Sample) : 0 ≤ play a G 0 es R L x := by
  induction es generalizing R L with
  | nil => exact hp _ _
  | cons e es ih =>
    simp only [play,Pi.zero_apply,add_zero,sub_zero,one_mul]
    exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)

omit [NeZero q] in
theorem square (hp : ∀ v x, 0 ≤ G v x) (hu : ∀ v x, G v x ≤ 1)
    (es : List Edge) (R : Graph d) (L : Tri) (x : Sample) (B : ℝ)
    (hb : Budget a b es L x B) :
    (play a G b es R L x)^2 ≤ B * play a G 0 es R L x := by
  induction es generalizing R L B with
  | nil =>
    rw [Budget] at hb
    simp only [play,valueAt]
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((hu _ _).trans hb) (hp _ _)
  | cons e es ih =>
    rw [Budget] at hb
    obtain ⟨C,_,hc,h₀,h₁⟩ := hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (fair_pos a G hp _ _ _ _))
    have h := add_le_add (ih (R.erase e) L C h₀) (ih (R.erase e) _ C h₁)
    have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + (b e L x)^2 by positivity)
    simp only [play,Pi.zero_apply,add_zero,sub_zero,one_mul]
    linarith only [ht,sq_nonneg ((1 - b e L x) * play a G b es (R.erase e) L x -
      (1 + b e L x) * play a G b es (R.erase e) (L + cell a e) x)]

theorem fair (es : List Edge) (R : Graph d) (L : Tri) :
    expectation X (play a G 0 es R L) = simulation χ a G es R L := by
  induction es generalizing R L with
  | nil => rfl
  | cons e es ih =>
    rw [simulation,← ih,← ih,← expectation_add,div_eq_inv_mul,← expectation_const_mul]
    apply congrArg (expectation _)
    funext x
    simp [play,div_eq_inv_mul]

def honest (q d m : ℕ) : Policy q d m := fun e _ x ↦ sign .left e x.1

omit [NeZero q] in
theorem clean (es : List Edge) (hn : es.Nodup) (R : Graph d) (hr : es.toFinset ⊆ R)
    (L : Tri) (x : Sample) :
    play a G (honest q d m) es R L x = valueAt a G R L x := by
  induction es generalizing R L with
  | nil => rfl
  | cons e es ih =>
    simp only [List.nodup_cons,List.toFinset_cons,Finset.insert_subset_iff] at hn hr
    have ht : es.toFinset ⊆ R.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hn.1 (List.mem_toFinset.mp hf),hr.2 hf⟩
    have h0 : correction (q := q) a e true true = 0 := by ext <;> simp [correction]
    have h := corner (q := q) a R L e hr.1 x.1 true true
    rw [h0,add_zero] at h
    rw [play,ih hn.2 _ ht,ih hn.2 _ ht]
    unfold valueAt cell
    rw [h,corner a R L e hr.1]
    cases hx : x.1 (Half.pair e).1 <;> simp [honest,sign,hx] <;> ring

omit [NeZero q] in
theorem energy (ρ : Edge → ℝ) (h : ∀ e L x, (b e L x)^2 ≤ (ρ e)^2)
    (es : List Edge) (L : Tri) (x : Sample) (B : ℝ)
    (hc : Real.exp ((es.map fun e ↦ (ρ e)^2).sum) ≤ B) :
    Budget a b es L x B := by
  induction es generalizing L B with
  | nil => simpa [Budget] using hc
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,Real.exp_add] at hc
    rw [Budget]
    refine ⟨_,(Real.exp_pos _).le,le_trans ?_ hc,ih _ _ le_rfl,ih _ _ le_rfl⟩
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [h e L x,Real.add_one_le_exp ((ρ e)^2)]

theorem bound (hp : ∀ v x, 0 ≤ G v x) (hu : ∀ v x, G v x ≤ 1)
    (es : List Edge) (R : Graph d) (L : Tri) (B : ℝ)
    (hb : ∀ x, Budget a b es L x B) :
    (expectation X (fun x ↦ |play a G b es R L x|))^2 ≤ B * simulation χ a G es R L := by
  rw [← fair,← expectation_const_mul]
  refine (Query.jensen _ _).trans (Span.mono_E _ ?_)
  intro x
  rw [sq_abs]
  exact square a G b hp hu es R L x B (hb x)


def toward (q d m : ℕ) (r : ℝ) : Policy q d m :=
  fun e _ x ↦ r * sign .left e x.1

/-- With probability r retain the actual product. Otherwise use a fair mask coin. -/
noncomputable def keepWith (r : ℝ) : List Edge → Graph d → Tri → Sample → ℝ
  | [], R, L, x => valueAt a G R L x
  | e :: es, R, L, x =>
    r * keepWith r es R L x + (1-r) *
      (keepWith r es (R.erase e) L x +
       keepWith r es (R.erase e) (L + cell a e) x) / 2

omit [NeZero q] in
theorem commute (r : ℝ) (e : Edge) (es : List Edge) (he : e ∉ es)
    (R : Graph d) (hr : e ∈ R) (L : Tri) (x : Sample) :
    play a G (toward q d m r) es R L x =
      play a G (toward q d m r) es (R.erase e)
        (L + if x.1 (Half.pair e).1 then cell a e else 0) x := by
  induction es generalizing R L with
  | nil =>
    have h0 : correction (q := q) a e true true = 0 := by ext <;> simp [correction]
    have h := corner (q := q) a R L e hr x.1 true true
    rw [h0,add_zero] at h
    simp only [play,valueAt]
    cases hx : x.1 (Half.pair e).1
    · simp [hx,h]
    · simp [hx,cell,corner a R L e hr]
  | cons f es ih =>
    simp only [List.mem_cons,not_or] at he
    have hi := Finset.mem_erase.mpr ⟨he.1,hr⟩
    rw [play,play,ih he.2 _ hi L,ih he.2 _ hi (L + cell a f),
      Finset.erase_right_comm,add_right_comm L (cell a f)]
    rfl

omit [NeZero q] in
theorem mixture (r : ℝ) (es : List Edge) (hn : es.Nodup) (R : Graph d)
    (hr : es.toFinset ⊆ R) (L : Tri) (x : Sample) :
    keepWith a G r es R L x = play a G (toward q d m r) es R L x := by
  induction es generalizing R L with
  | nil => rfl
  | cons e es ih =>
    simp only [List.nodup_cons,List.toFinset_cons,Finset.insert_subset_iff] at hn hr
    have ht : es.toFinset ⊆ R.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hn.1 (List.mem_toFinset.mp hf),hr.2 hf⟩
    rw [keepWith,play,ih hn.2 _ hr.2,ih hn.2 _ ht,ih hn.2 _ ht,
      commute a G r e es hn.1 R hr.1 L x]
    cases hx : x.1 (Half.pair e).1 <;> simp [toward,sign,hx] <;> ring

omit [NeZero q] in
theorem full (es : List Edge) (R : Graph d) (L : Tri) (x : Sample) :
    keepWith a G 1 es R L x = valueAt a G R L x := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [keepWith,ih]

omit [NeZero q] in
theorem cost (r : ℝ) (es : List Edge) (L : Tri) (x : Sample) (B : ℝ) :
    Budget a (toward q d m r) es L x B ↔ (1 + r^2)^es.length ≤ B := by
  induction es generalizing L B with
  | nil => simp [Budget]
  | cons e es ih =>
    have h : (toward q d m r e L x)^2 = r^2 := by
      unfold toward sign
      dsimp
      split <;> ring
    rw [Budget,h,List.length_cons,pow_succ' (1+r^2) es.length]
    constructor
    · rintro ⟨C,_,hc,h₀,_⟩
      exact (mul_le_mul_of_nonneg_left ((ih _ _).mp h₀) (by positivity)).trans hc
    · exact fun hh ↦ ⟨_,by positivity,hh,(ih _ _).mpr le_rfl,(ih _ _).mpr le_rfl⟩

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Shared.Suffix

theorem uniform (P Q : Polynomial ℕ) (hl : Hard Reorder.Block.cubic) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∀ (R : Graph (blockSize k)) (es : List (Triangle.Index (blockSize k))),
          es.Nodup → es.toFinset ⊆ R → ¬ Difficult k (R \ es.toFinset) →
          ∀ (L : TableAt blockSize k) (b : Policy (modulus k) (blockSize k) (auxCount k)),
            (∀ x, Budget (cutoff k) b es L x ↑(Q.eval k : ℕ)) →
            expectation (Pair.instanceDraw (blockSize k) (auxCount k) (narrow k))
              (fun x ↦ |play (cutoff k) G b es R L x|) ≤ η k := by
  obtain ⟨ε,hε,hw⟩ := SingleCell.uniform P hl
  refine ⟨fun k ↦ Real.sqrt ((↑(Q.eval k : ℕ) : ℝ) * max (ε k) 0),?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_le ?_ (negligible_polynomial_mul hε Q)
    intro k
    rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  intro k D hd E t i z y G R es hn hr hf L b hb
  have hu : ∀ v x, G v x ≤ 1 := by
    intro v x
    have h₁ {α : Type} (U : ProbComp α) (B : α → ProbComp Bool) : score U B ≤ 1 := by
      simpa only [score, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | U >>= B] ≤ 1 from probOutput_le_one)
    have h₂ {α : Type} (U : ProbComp α) (B : α → ProbComp Bool) : 0 ≤ score U B :=
      ENNReal.toReal_nonneg
    unfold G response acceptance
    rw [sq_le_one_iff_abs_le_one,abs_le]
    have h₃ {α : Type} (U : ProbComp α) (B C : α → ProbComp Bool) :
        -1 ≤ score U B - score U C ∧ score U B - score U C ≤ 1 := by
      constructor <;> linarith [h₁ U B,h₁ U C,h₂ U B,h₂ U C]
    exact h₃ _ _ _
  have ht := (hw k D hd E t i z y R es hn hr hf L).2
  rw [exact_sum _ _ G es hn R hr L,add_sub_cancel_left] at ht
  apply Real.le_sqrt_of_sq_le
  refine (bound (narrow k) (cutoff k) G b (fun _ _ ↦ sq_nonneg _) hu es R L _ hb).trans ?_
  exact mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) (Nat.cast_nonneg _)

/-- A product may be kept independently at each position at inverse square root rate. -/
theorem retained (P : Polynomial ℕ) (hl : Hard Reorder.Block.cubic) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∀ (R : Graph (blockSize k)) (es : List (Triangle.Index (blockSize k))),
          es.Nodup → es.toFinset ⊆ R → ¬ Difficult k (R \ es.toFinset) →
          ∀ (L : TableAt blockSize k) (r : ℝ), es.length * r^2 ≤ 1 →
            expectation (Pair.instanceDraw (blockSize k) (auxCount k) (narrow k))
              (fun x ↦ |keepWith (cutoff k) G r es R L x|) ≤ η k := by
  obtain ⟨η,hη,hw⟩ := uniform P 3 hl
  refine ⟨η,hη,?_⟩
  intro k D hd E t i z y G R es hn hr hf L r h
  simp_rw [mixture (cutoff k) G r es hn R hr]
  apply hw k D hd E t i z y R es hn hr hf L
  intro x
  rw [cost]
  have hs : 1 + r^2 ≤ Real.exp (r^2) := by linarith [Real.add_one_le_exp (r^2)]
  refine (pow_le_pow_left₀ (by positivity) hs es.length).trans ?_
  rw [← Real.exp_nat_mul]
  refine (Real.exp_le_exp.mpr h).trans ?_
  norm_num
  linarith [Real.exp_one_lt_d9]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.SingleCell.Tilt
