import FormalProof4FHE.LWE.GSWOneCircularMaskCellTilt

/-! # Shared vertex guesses with an exact overlap bound -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.Overlap
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic


variable {d : ℕ}

def bit (s : Bits d) (S : Finset (Fin d)) (i : Fin d) (b : Bool) : ℝ :=
  if i ∈ S then if b = s i then 2 else 0 else 1

def weight (s : Bits d) (S : Finset (Fin d)) (y : Bits d) : ℝ :=
  ∏ i, bit s S i (y i)

noncomputable def avg (f : Bits d → ℝ) := (∑ y, f y) / 2^d

theorem gram (s : Bits d) (S T : Finset (Fin d)) :
    avg (fun y ↦ weight s S y * weight s T y) = 2^(S ∩ T).card := by
  have h (i : Fin d) : (∑ b, bit s S i b * bit s T i b) =
      2 * (if i ∈ S ∩ T then 2 else 1) := by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> cases hb : s i <;>
      norm_num [Fintype.sum_bool,bit,hs,ht,hb]
  unfold avg weight
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ bit s S i b * bit s T i b)]
  simp_rw [h]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  rw [show Finset.univ.filter (fun i ↦ i ∈ S ∩ T) = S ∩ T by ext; simp]
  simp [show (2:ℝ)^d ≠ 0 by positivity]

theorem normalized (s : Bits d) (S : Finset (Fin d)) :
    avg (weight s S) = 1 := by
  have h : weight s ∅ = fun _ ↦ 1 := by funext y; simp [weight,bit]
  simpa only [h,mul_one,Finset.inter_empty,Finset.card_empty,pow_zero] using gram s S ∅

theorem support (s y : Bits d) (S : Finset (Fin d)) (h : weight s S y ≠ 0) :
    ∀ i ∈ S, y i = s i := by
  intro i hi
  by_contra hn
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit,hi,hn]))

abbrev Law (d : ℕ) := Finset (Fin d) → ℝ

def mix (s : Bits d) (p : Law d) (y : Bits d) := ∑ S, p S * weight s S y

def cost (p : Law d) :=
  ∑ S, ∑ T, p S * p T * (2:ℝ)^(S ∩ T).card

theorem norm (s : Bits d) (p : Law d) :
    avg (fun y ↦ (mix s p y)^2) = cost p := by
  unfold cost
  simp_rw [← gram s]
  unfold avg mix
  simp only [sq,Finset.sum_mul,Finset.mul_sum,Finset.sum_div,mul_div_assoc']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

theorem cs (s : Bits d) (p : Law d) (f : Bits d → ℝ)
    (hp : ∀ y, 0 ≤ f y) (hu : ∀ y, f y ≤ 1) (B : ℝ) (hb : cost p ≤ B) :
    (avg (fun y ↦ mix s p y * f y))^2 ≤ B * avg f := by
  have h : (avg (fun y ↦ mix s p y * f y))^2 ≤
      avg (fun y ↦ (mix s p y)^2) * avg (fun y ↦ (f y)^2) := by
    unfold avg
    rw [div_pow,div_mul_div_comm,sq ((2:ℝ)^d)]
    exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
  rw [norm] at h
  refine h.trans (mul_le_mul hb ?_ ?_ ?_)
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ by
      nlinarith [hp y,hu y]) (by positivity)
  · unfold avg
    positivity
  · refine le_trans ?_ hb
    rw [← norm s]
    unfold avg
    positivity

section Table
variable {q m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "X" => Pair.instanceDraw d m χ
local notation "Sample" => Bits d × BatchTranscript (ZMod q) d m
variable (a : ℕ) (G : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
  (R U : Graph d) (L : BatchTranscript (ZMod q) d (d.choose 2))

def perturb (s y : Bits d) : Recycle.Vec q (d.choose 2) :=
  fun c ↦ if c ∈ U then Tangent.outer a (-binaryEmbed y + binaryEmbed s) c else 0

omit [NeZero q] in
theorem untouched (s y : Bits d) (S : Finset (Fin d)) (h : weight s S y ≠ 0)
    (c : Triangle.Index d)
    (hc : c ∉ U ∨ (Half.pair c).1 ∈ S ∨ (Half.pair c).2 ∈ S) :
    perturb (q := q) a U s y c = 0 := by
  rcases hc with hi|hi|hi
  · simp [perturb,hi]
  all_goals simp [perturb,Tangent.outer,binaryEmbed,support s y S h _ hi]

omit [NeZero q] in
theorem affine (hu : U ⊆ R) (s y : Bits d) :
    signal a R s + payload L s + perturb a U s y =
      signal a (R \ U) s + payload (L + restrict U (tangent a y)) s := by
  have he : payload (q := q) (tangent a y) s =
      Triangle.signal a s + Tangent.outer a (-binaryEmbed y + binaryEmbed s) := by
    simp only [payload,tangent,← Tangent.phase (q := q) a s (-binaryEmbed y)]
    abel
  have ht : payload (L + restrict U (tangent a y)) s =
      payload L s + payload (restrict U (tangent a y)) s := by
    simp only [payload,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ht]
  funext c
  simp only [Pi.add_apply,restricted,he]
  by_cases h : c ∈ U
  · simp [signal,perturb,h,hu h,add_assoc,add_comm,add_left_comm]
  simp [signal,perturb,h]

def sample (x : Sample) (y : Bits d) :=
  G (signal a R x.1 + payload L x.1 + perturb a U x.1 y) x

noncomputable def trial (p : Sample → Law d) (x : Sample) :=
  avg fun y ↦ mix x.1 (p x) y * sample a G R U L x y

theorem transfer (hp : ∀ v x, 0 ≤ G v x) (ht : ∀ v x, G v x ≤ 1) (hu : U ⊆ R)
    (p : Sample → Law d) (B ε : ℝ) (hn : 0 ≤ B) (hb : ∀ x, cost (p x) ≤ B)
    (hl : ∀ K, mass χ a G (R \ U) K ≤ ε) :
    (expectation X (fun x ↦ |trial a G R U L p x|))^2 ≤ B * ε := by
  refine (Query.jensen _ _).trans ?_
  have he : expectation X (fun x ↦ avg (sample a G R U L x)) =
      avg (fun y ↦ mass χ a G (R \ U) (L + restrict U (tangent a y))) := by
    unfold expectation avg sample mass
    simp only [affine a R U L hu,expectation,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
    rw [Finset.sum_comm]
  refine le_trans (b := expectation X (fun x ↦ B * avg (sample a G R U L x))) ?_ ?_
  · apply Span.mono_E
    intro x
    rw [sq_abs]
    exact cs x.1 (p x) _ (fun _ ↦ hp _ _) (fun _ ↦ ht _ _) B (hb x)
  rw [expectation_const_mul,he]
  apply mul_le_mul_of_nonneg_left _ hn
  unfold avg
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun _ _ ↦ hl _).trans ?_
  simp [Bits,mul_comm]

omit [NeZero q] in
theorem covered (x : Sample) (p : Law d) (hp : ∑ S, p S = 1)
    (hc : ∀ S, p S ≠ 0 → ∀ c ∈ U, (Half.pair c).1 ∈ S ∨ (Half.pair c).2 ∈ S) :
    trial a G R U L (fun _ ↦ p) x = valueAt a G R L x := by
  have he (y : Bits d) (S : Finset (Fin d)) :
      p S * weight x.1 S y * sample a G R U L x y =
      p S * weight x.1 S y * valueAt a G R L x := by
    by_cases hs : p S = 0
    · simp [hs]
    by_cases hy : weight x.1 S y = 0
    · simp [hy]
    have hz : perturb (q := q) a U x.1 y = 0 := by
      funext c
      apply untouched a U x.1 y S hy c
      exact or_iff_not_imp_left.mpr fun h ↦ hc S hs c (not_not.mp h)
    simp [sample,hz,valueAt]
  unfold trial avg mix
  simp only [Finset.sum_mul,he]
  rw [Finset.sum_comm]
  have hn (S : Finset (Fin d)) : (∑ y, weight x.1 S y) = 2^d := by
    have hh := normalized x.1 S
    unfold avg at hh
    exact (div_eq_one_iff_eq (by positivity)).mp hh
  simp only [← Finset.sum_mul,← Finset.mul_sum,hn,hp,one_mul]
  field_simp

end Table

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Shared.Suffix

theorem uniform (P Q : Polynomial ℕ) (hl : Hard Reorder.Block.cubic) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∀ (R U : Graph (blockSize k)), U ⊆ R → ¬ Difficult k (R \ U) →
          ∀ (L : TableAt blockSize k) (p : Context blockSize k → Law (blockSize k)),
            (∀ x, cost (p x) ≤ ↑(Q.eval k : ℕ)) →
            expectation (Pair.instanceDraw (blockSize k) (auxCount k) (narrow k))
              (fun x ↦ |trial (cutoff k) G R U L p x|) ≤ η k := by
  obtain ⟨ε,hε,hw⟩ := sparse P hl
  refine ⟨fun k ↦ Real.sqrt ((↑(Q.eval k : ℕ) : ℝ) * max (ε k) 0),?_,?_⟩
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_le ?_ (negligible_polynomial_mul hε Q)
    intro k
    rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  intro k D hd E t i z y G R U hr hf L p hb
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
  apply Real.le_sqrt_of_sq_le
  exact transfer (narrow k) (cutoff k) G R U L (fun _ _ ↦ sq_nonneg _) hu hr p _ _
    (Nat.cast_nonneg _) hb (fun K ↦ (hw k D hd E t i z y _ hf K).trans (le_max_left _ _))

section FixedSize
open Finset

theorem ratio (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n t j : ℕ)
    (h : (t:ℝ) ≤ n * r) (hj : j ≤ t) :
    ((n-j).choose (t-j) : ℝ) ≤ n.choose t * r^j := by
  induction j generalizing n t with
  | zero => simp
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases n with
      | zero => simp at h; linarith [Nat.cast_nonneg (α := ℝ) t]
      | succ n =>
        simp only [Nat.cast_succ] at h
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,pow_succ']
        refine (ih n t (by nlinarith) (by omega)).trans ?_
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n+1)
        have he : ((n:ℝ)+1) * n.choose t =
            (n+1).choose (t+1) * ((t:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq n t
        rw [he]
        nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ((n+1).choose (t+1)) : (0:ℝ) ≤ _)]

noncomputable def layer (V : Finset (Fin d)) (t : ℕ) : Law d :=
  fun S ↦ if S ∈ V.powersetCard t then (V.card.choose t : ℝ)⁻¹ else 0

theorem layer_sum (V : Finset (Fin d)) (t : ℕ) (ht : t ≤ V.card) :
    ∑ S, layer V t S = 1 := by
  have hp : (V.card.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  unfold layer
  rw [← sum_filter,show univ.filter (· ∈ V.powersetCard t) = V.powersetCard t by ext; simp]
  simp [hp]

theorem row (V S : Finset (Fin d)) (t : ℕ) (hs : S ∈ V.powersetCard t)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (h : (t:ℝ) ≤ V.card * r) :
    ∑ T, layer V t T * (2:ℝ)^(S ∩ T).card ≤ (1+r)^t := by
  obtain ⟨hsv,hst⟩ := mem_powersetCard.mp hs
  have hp : (0:ℝ) < V.card.choose t := by
    exact_mod_cast Nat.choose_pos (hst ▸ card_le_card hsv : t ≤ V.card)
  have he (T : Finset (Fin d)) :
      (2:ℝ)^(S ∩ T).card = ∑ A ∈ S.powerset, if A ⊆ T then (1:ℝ) else 0 := by
    rw [← sum_filter,show S.powerset.filter (· ⊆ T) = (S ∩ T).powerset by
      ext; simp [subset_inter_iff]]
    simp
  have hv := prod_one_add (f := fun _ : Fin d ↦ r) S
  simp only [prod_const,hst] at hv
  rw [hv]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun A ha ↦ ?_
  have has := mem_powerset.mp ha
  have hat : A.card ≤ t := hst ▸ card_le_card has
  simp only [layer,ite_mul,zero_mul]
  rw [← sum_filter,show univ.filter (· ∈ V.powersetCard t) = V.powersetCard t by ext; simp]
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,sum_const,card_filter_powersetCard_subset A V t (has.trans hsv) hat,
    nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hp,mul_comm (r^_)]
  exact ratio r hr hr' V.card t A.card h hat

theorem layer_cost (V : Finset (Fin d)) (t : ℕ) (ht : t ≤ V.card)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (h : (t:ℝ) ≤ V.card * r) :
    cost (layer V t) ≤ (1+r)^t := by
  unfold cost
  calc
    _ ≤ ∑ S, layer V t S * (1+r)^t := by
      refine sum_le_sum fun S _ ↦ ?_
      simp_rw [mul_assoc,← mul_sum]
      by_cases hs : S ∈ V.powersetCard t
      · exact mul_le_mul_of_nonneg_left (row V S t hs r hr hr' h)
          (by unfold layer; split <;> positivity)
      simp [layer,hs]
    _ = _ := by rw [← sum_mul,layer_sum V t ht,one_mul]
end FixedSize

theorem small (V : Finset (Fin d)) (t : ℕ) (ht : t^2 ≤ V.card) :
    cost (layer V t) ≤ 3 := by
  have ht' : t ≤ V.card := by nlinarith
  by_cases hz : t = 0
  · subst t
    exact (layer_cost V 0 ht' 0 le_rfl (by norm_num) (by simp)).trans (by norm_num)
  have hp : 0 < (t:ℝ) := by positivity
  have hr : (1:ℝ)/t ≤ 1 := (div_le_iff₀ hp).mpr (by
    rw [one_mul]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have hb : (t:ℝ) ≤ V.card * (1/(t:ℝ)) := by
    rw [← mul_div_assoc,div_eq_mul_inv,mul_one,← div_eq_mul_inv,le_div_iff₀ hp,← sq]
    exact_mod_cast ht
  refine (layer_cost V t ht' _ (by positivity) hr hb).trans ?_
  have he : 1 + 1/(t:ℝ) ≤ Real.exp (1/t) := by linarith [Real.add_one_le_exp (1/(t:ℝ))]
  refine (pow_le_pow_left₀ (by positivity) he t).trans ?_
  rw [← Real.exp_nat_mul,mul_one_div,div_self hp.ne']
  linarith [Real.exp_one_lt_d9]

theorem stars (P : Polynomial ℕ) (hl : Hard Reorder.Block.cubic) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∀ (R U : Graph (blockSize k)), U ⊆ R → ¬ Difficult k (R \ U) →
          ∀ (L : TableAt blockSize k) (V : Context blockSize k → Finset (Fin (blockSize k)))
            (j : Context blockSize k → ℕ), (∀ x, (j x)^2 ≤ (V x).card) →
            expectation (Pair.instanceDraw (blockSize k) (auxCount k) (narrow k))
              (fun x ↦ |trial (cutoff k) G R U L (fun w ↦ layer (V w) (j w)) x|) ≤ η k := by
  obtain ⟨η,hη,hw⟩ := uniform P 3 hl
  refine ⟨η,hη,?_⟩
  intro k D hd E t i z y G R U hr hf L V j hj
  apply hw k D hd E t i z y R U hr hf L
  intro x
  simpa using small (V x) (j x) (hj x)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.Overlap
