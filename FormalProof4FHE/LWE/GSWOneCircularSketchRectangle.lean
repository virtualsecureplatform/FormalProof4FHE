import FormalProof4FHE.LWE.GSWOneCircularSketchNoisy
import FormalProof4FHE.LWE.GSWOneCircularSwitchSupport

/-! # Joint mask and body interactions at a single binary secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch.Rectangle
open GSWSampling GSWSelfKey Security Interaction Internal.Shuffle
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Support

variable {q n m : ℕ} [NeZero q]
local notation "Mat" => Mask q n m
local notation "V" => Vec q m
local notation "Response" => (Mat → V → ℝ)

def mix (T : Groups m) (x b : V) : V := fill T x (restrict T b)

variable (s : Bits n) (y : Vec q m) (F : Mask q n m → Vec q m → ℝ)

noncomputable def observe (T : Groups m) :=
  𝔼 A : Mat, 𝔼 x : V, F A (mix T x (vecMul (binaryEmbed s) A + y))

noncomputable def term (S : Groups m) := coeff (observe s y F) S

variable (j : Fin m) (i : Fin n)

theorem shifted (r : ZMod q) (T : Groups m) :
    (𝔼 A : Mat, 𝔼 x : V, F (A + entry j i r) (mix T x (vecMul (binaryEmbed s) A + y))) =
      𝔼 A : Mat, 𝔼 x : V, F A (mix T x
        (vecMul (binaryEmbed s) A + y - vecMul (binaryEmbed s) (entry j i r))) := by
  refine Fintype.expect_equiv (Equiv.addRight (entry j i r)) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight,vecMul_add,add_right_comm
    (vecMul (binaryEmbed s) A) (vecMul (binaryEmbed s) (entry j i r)),add_sub_cancel_right]

theorem average (T : Groups m) :
    observe s y (resample j i F) T =
      𝔼 A : Mat, 𝔼 x : V, 𝔼 r : ZMod q, F A (mix T x
        (vecMul (binaryEmbed s) A + y - vecMul (binaryEmbed s) (entry j i r))) := by
  unfold observe resample
  have swap (H : Mat → V → ZMod q → ℝ) :
      (𝔼 A, 𝔼 x, 𝔼 r, H A x r) = 𝔼 r, 𝔼 A, 𝔼 x, H A x r := by
    conv_rhs => rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun a _ ↦ Finset.expect_comm _ _ (H a)
  rw [swap,swap (fun A x r ↦ F A (mix T x
        (vecMul (binaryEmbed s) A + y - vecMul (binaryEmbed s) (entry j i r))))]
  exact Finset.expect_congr rfl fun r _ ↦ shifted s y F j i r T

theorem erase_body (T : Groups m) (hi : s i = true) :
    observe s y (resample j i F) T = observe s y F (T.erase j) := by
  rw [average,observe]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  let b := vecMul (binaryEmbed s) A + y
  by_cases hj : j ∈ T
  · have he (x : V) :
        (𝔼 r : ZMod q, F A (mix T x (b - vecMul (binaryEmbed s) (entry j i r)))) =
        𝔼 r : ZMod q, F A (mix (T.erase j) (x + fun l ↦ if l = j then r else 0) b) := by
      refine Fintype.expect_equiv (Equiv.subLeft (b j - x j)) _ _ fun r ↦ ?_
      apply congrArg (F A)
      funext l
      rw [product j s]
      by_cases hl : l = j
      · subst l
        simp [mix,fill,restrict,hj,hi]
        abel
      simp [mix,fill,restrict,hl]
    refine (Finset.expect_congr rfl fun x _ ↦ he x).trans ?_
    rw [Finset.expect_comm]
    refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := ZMod q)) _)
    refine Finset.expect_congr rfl fun r _ ↦ ?_
    exact Fintype.expect_equiv (Equiv.addRight (fun l ↦ if l = j then r else 0))
      _ _ fun _ ↦ rfl
  rw [Finset.erase_eq_of_notMem hj]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := ZMod q)) _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  apply congrArg (F A)
  funext l
  rw [product j s]
  by_cases hl : l = j
  · simp [mix,fill,hl,hj]
  simp [mix,fill,restrict,hl]

theorem erase_coeff (f : Groups m → ℝ) (S : Groups m) :
    coeff (fun T ↦ f (T.erase j)) S = if j ∈ S then 0 else coeff f S := by
  rw [inversion]
  split
  next hj =>
    conv_lhs => arg 1; rw [← Finset.insert_erase hj]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase _ _),← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun W hW ↦ ?_
    have hn : j ∉ W := fun h ↦ Finset.notMem_erase _ _ ((Finset.mem_powerset.mp hW) h)
    rw [Finset.card_insert_of_notMem hn,pow_succ,Finset.sdiff_insert,Finset.erase_idem]
    ring
  next hj =>
    rw [inversion]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.erase_eq_of_notMem (show j ∉ S \ W from fun h ↦ hj (Finset.mem_sdiff.mp h).1)]

theorem average_term (S : Groups m) :
    term s y (resample j i F) S =
      if j ∈ S ∧ s i = true then 0 else term s y F S := by
  cases hi : s i
  · have hz (r : ZMod q) : vecMul (binaryEmbed s) (entry j i r) = 0 := by
      rw [product j s,hi]
      simp; rfl
    have he : observe s y (resample j i F) = observe s y F := by
      funext T
      rw [average]
      simp only [hz,sub_zero,Finset.expect_const Finset.univ_nonempty,observe]
    simp [term,he]
  · have he := funext (fun T ↦ erase_body s y F j i T hi)
    simp only [term,he,erase_coeff,and_true]

def pattern (s : Bits n) (S : Groups m) (j : Fin m) (i : Fin n) : Bool :=
  decide (j ∈ S) && s i

theorem pick_term (S : Groups m) (b : Bool) :
    term s y (pick j i b F) S =
      if b = pattern s S j i then term s y F S else 0 := by
  have hs (G : Response) : term s y (F-G) S = term s y F S - term s y G S := by
    simp only [term,inversion,observe,Pi.sub_apply,Finset.expect_sub_distrib,
      mul_sub,Finset.sum_sub_distrib]
  cases b <;> by_cases hj : j ∈ S <;> cases hi : s i <;>
    simp [pick,hs,average_term,pattern,hj,hi]

noncomputable def project (P : Fin m → Bits n) (G : Response) :=
  Finset.univ.toList.foldr (fun l ↦ component l (P l)) G

theorem column (S : Groups m) (v : Bits n) :
    term s y (component j v F) S =
      if v = pattern s S j then term s y F S else 0 := by
  have he (I : List (Fin n)) :
      term s y (I.foldr (fun a ↦ pick j a (v a)) F) S =
        if ∀ a ∈ I, v a = pattern s S j a then term s y F S else 0 := by
    induction I with
    | nil => simp
    | cons a I ih =>
      rw [List.foldr_cons,pick_term,ih]
      by_cases h : v a = pattern s S j a <;> simp [h]
  rw [component,he]
  simp [funext_iff]

theorem rectangle (S : Groups m) (P : Fin m → Bits n) :
    term s y (project P F) S = if P = pattern s S then term s y F S else 0 := by
  have he (I : List (Fin m)) :
      term s y (I.foldr (fun l ↦ component l (P l)) F) S =
        if ∀ l ∈ I, P l = pattern s S l then term s y F S else 0 := by
    induction I with
    | nil => simp
    | cons l I ih =>
      rw [List.foldr_cons,column,ih]
      by_cases h : P l = pattern s S l <;> simp [h]
  rw [project,he]
  simp [funext_iff]

variable (χ : ProbComp (ZMod q)) (z : Bits n → Vec q m)
  (D : BatchTranscript (ZMod q) n m → ProbComp Bool)

noncomputable def rawResponse (A : Mat) (x : V) := accept (D (A,x))

noncomputable def errorMass (e : V) := Pr[= e | ProbComp.sampleIID m χ].toReal

noncomputable def partialScore (T : Groups m) :=
  𝔼 x : V, score (raw χ z) (partialTest D (fun _ ↦ x) T)

theorem partial_formula (T : Groups m) :
    partialScore χ z D T =
      𝔼 t : Bits n, ∑ e : V, errorMass χ e * observe t (z t + e) (rawResponse D) T := by
  have hs (x : V) :
      score (raw χ z) (partialTest D (fun _ ↦ x) T) =
        𝔼 A : Mat, 𝔼 t : Bits n, ∑ e : V, errorMass χ e *
          rawResponse D A (mix T x (vecMul (binaryEmbed t) A + (z t + e))) := by
    unfold score accept raw
    simp only [bind_assoc,pure_bind]
    rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [probOutput_bind_eq_sum_fintype,ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
    simp only [ENNReal.toReal_mul,partialTest,rawResponse,accept,errorMass,mix,add_assoc]
  unfold partialScore
  simp_rw [hs]
  rw [Finset.expect_comm]
  simp only [observe,Finset.mul_expect,← Finset.expect_sum_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun _ _ ↦ ?_
  rw [Finset.expect_comm]

noncomputable def difference (S : Groups m) :=
  𝔼 x : V, gap χ z D (fun _ ↦ x) S

theorem coefficient (S : Groups m) :
    coeff (difference χ z D) S =
      𝔼 t : Bits n, ∑ e : V, errorMass χ e *
        (term t (z t + e) (rawResponse D) S - term t e (rawResponse D) S) := by
  have he (T : Groups m) : difference χ z D T = partialScore χ z D T - partialScore χ 0 D T := by
    simp only [difference,gap,partialScore,Finset.expect_sub_distrib]
  rw [inversion]
  simp only [he,partial_formula,Pi.zero_apply,zero_add,← Finset.expect_sub_distrib,
    ← Finset.sum_sub_distrib,← mul_sub,Finset.mul_expect,← Finset.expect_sum_comm,term,inversion]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
  ring

noncomputable def truncate (B : Finset (Bits n)) (t : Bits n) := if t ∈ B then z t else 0

noncomputable def contribution (S : Groups m) (t : Bits n) :=
  let G := project (pattern t S) (rawResponse D)
  ∑ e : V, errorMass χ e * (term t (z t + e) G S - term t e G S)

theorem joint (B : Finset (Bits n)) (S : Groups m) :
    coeff (difference χ (truncate z B) D) S =
      𝔼 t : Bits n, if t ∈ B then contribution χ z D S t else 0 := by
  rw [coefficient]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  by_cases ht : t ∈ B <;> simp [truncate,ht,contribution,rectangle]

theorem full_set :
    difference χ z D Finset.univ = score (raw χ z) D - score (raw χ 0) D := by
  have h (x : V) : partialTest D (fun _ ↦ x) Finset.univ = D := by
    funext X
    have hh : fill Finset.univ x (restrict Finset.univ X.2) = X.2 := by
      funext i; simp [fill,restrict]
    simp only [partialTest,hh]
  simp only [difference,gap,h,Finset.expect_const Finset.univ_nonempty]

theorem truncation (B : Finset (Bits n)) :
    |score (raw χ z) D - score (raw χ (truncate z B)) D| ≤ missed B := by
  let H := fun (A : Mat) (t : Bits n) (v : V) ↦ accept (ProbComp.sampleIID m χ >>= fun e ↦
    D (A,vecMul (binaryEmbed t) A + v + e))
  have he (f : Bits n → V) : score (raw χ f) D = 𝔼 A, 𝔼 t, H A t (f t) := by
    unfold score accept raw
    simp only [bind_assoc,pure_bind]
    rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
    rfl
  have hb (A : Mat) (t : Bits n) (v : V) : H A t v ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    change _ ≤ (1:ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [he,he,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  unfold truncate
  split
  · simp
  exact abs_sub_le_iff.mpr ⟨by linarith [(hb A t (z t)).2,(hb A t 0).1],
    by linarith [(hb A t (z t)).1,(hb A t 0).2]⟩

noncomputable def large (h : ℕ) (B : Finset (Bits n)) :=
  ∑ S ∈ Finset.univ \ small m h, 𝔼 t, if t ∈ B then contribution χ z D S t else 0

theorem remove (h : ℕ) (B : Finset (Bits n)) {ε : ℝ}
    (hb : ∀ T : Groups m, T.card ≤ h → |difference χ (truncate z B) D T| ≤ ε)
    (hp : 0 ≤ ε) :
    |score (raw χ z) D - score (raw χ 0) D - large χ z D h B| ≤
      missed B + (((m:ℝ)+1)*2)^h * ε := by
  let f := difference χ (truncate z B) D
  have ht : |score (raw χ z) D - score (raw χ 0) D - f Finset.univ| ≤ missed B := by
    rw [show f Finset.univ = _ from full_set χ (truncate z B) D,sub_sub_sub_cancel_right]
    exact truncation χ z D B
  refine (abs_sub_le _ (f Finset.univ) _).trans (add_le_add ht ?_)
  have he := Interaction.expand f Finset.univ
  simp only [monomialAt,Finset.subset_univ,ite_true,mul_one] at he
  have hh : large χ z D h B = ∑ S ∈ Finset.univ \ small m h, coeff f S := by
    unfold large f
    simp_rw [joint]
  rw [he,hh,← Finset.sum_sdiff (Finset.subset_univ (small m h)),add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (low_function f h hp hb)

variable (L : ∀ k, ViewObserver k)

noncomputable def target (k : ℕ) :=
  large (fresh k) (signal (native k) (publicSamples k))
    (liftObserver (native k) (dimension k) (publicSamples k) (L k))
    (Noisy.depth k) (window k)

theorem approximation : ∀ᶠ k in Filter.atTop,
    |full fresh L k - (|target L k|)| ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  filter_upwards [eventually_polynomial_lt (((rowPolynomial+1)*2)^2),Filter.eventually_ge_atTop 1]
    with k h hk
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,rowPolynomial_eval] at h
  have he := Noisy.margin k _ h.le
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he
  rw [full,raw_advantage]
  refine (abs_abs_sub_abs_le _ _).trans
    (le_trans ?_ (add_le_add (small_window_loss k hk) he))
  apply remove _ _ _ _ _ _ (Real.sqrt_nonneg _)
  intro T ht
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  refine (Noisy.fresh_gap hk T _ _ _).trans (Real.sqrt_le_sqrt ?_)
  gcongr
  exact one_le_pow₀ (by norm_num)

theorem negligible_error : negligible (fun k ↦ ENNReal.ofReal
    |full fresh L k - (|target L k|)|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [approximation L] with k hk
  exact ENNReal.ofReal_le_ofReal hk

theorem circular_iff :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (L k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |target L k|) := by
  have h := negligible_error L
  change negligible (fun k ↦ ENNReal.ofReal (full fresh L k)) ↔ _
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro k
    exact ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active

abbrev Position (n m : ℕ) := Fin n × Fin m

def lookup (A : Mat) (p : Position n m) := A p.1 p.2

def covers {d : ℕ} (u : Fin d → Position n m) (t : Bits n) (S : Groups m) :=
  (ones t) ×ˢ S ⊆ Finset.univ.image u

theorem missing (S : Groups m) (hj : j ∈ S) (hi : s i = true)
    (hf : independent j i F) : term s y F S = 0 := by
  have he : resample j i F = F := by
    funext A x
    simp only [resample,hf A x,Finset.expect_const Finset.univ_nonempty]
  simpa only [he,hj,hi,and_self,↓reduceIte] using average_term s y F j i S

theorem term_sum {I : Type} [Fintype I] (K : I → Response) (S : Groups m) :
    term s y (∑ u, K u) S = ∑ u, term s y (K u) S := by
  simp only [term,inversion,observe,Finset.sum_apply,Finset.expect_sum_comm,Finset.mul_sum]
  rw [Finset.sum_comm]

variable {C : Type} [Fintype C] {d : ℕ} (coins : ProbComp C)
  (T : Vec q m → C → Tree (Position n m) (ZMod q) d)

def reads : Prop := ∀ A x, rawResponse D A x =
  accept (coins >>= fun c ↦ Tree.run (lookup A) (T x c))

def avoids (s : Bits n) (S : Groups m) := ∀ (A : Mat) x c,
  ¬ covers (Tree.path (lookup A) (T x c)) s S

noncomputable def replay (u : Fin d → Position n m) (A : Mat) (x : V) :=
  accept (coins >>= fun c ↦ Tree.replay (T x c) u (lookup A ∘ u))

omit [NeZero q] [Fintype C] in
theorem replay_zero (u : Fin d → Position n m) (S : Groups m)
    (h : avoids T s S) (hc : covers u s S) : replay coins T u = 0 := by
  funext A x
  have he (c : C) : u ≠ Tree.path (lookup A) (T x c) := by
    intro he
    exact h A x c (he ▸ hc)
  simp [replay,Tree.replay_eq,he,accept]

omit [NeZero q] [Fintype C] in
theorem replay_free (u : Fin d → Position n m) (hu : (i,j) ∉ Finset.univ.image u) :
    independent j i (replay coins T u) := by
  intro A x r
  have he : lookup (A + entry j i r) ∘ u = lookup A ∘ u := by
    funext a
    have hn : ¬ ((u a).1 = i ∧ (u a).2 = j) :=
      fun h ↦ hu (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Prod.ext h.1 h.2⟩)
    simp [lookup,Matrix.add_apply,entry,hn]
  simp only [replay,he]

theorem invisible (S : Groups m) (hd : reads D coins T) (h : avoids T s S) :
    term s y (rawResponse D) S = 0 := by
  have he : rawResponse D = ∑ u, replay coins T u := by
    funext A x
    rw [hd A x,Tree.random_replay]
    simp only [Finset.sum_apply,replay]
  rw [he,term_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hc : covers u s S
  · rw [replay_zero s coins T u S h hc]
    simp [term,inversion,observe]
  obtain ⟨⟨a,b⟩,hab,hu⟩ := Finset.not_subset.mp hc
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact missing s y _ b a S hb (Finset.mem_filter.mp ha).2 (replay_free b a coins T u hu)

theorem no_rectangle (S : Groups m) (hd : reads D coins T) (h : avoids T s S) :
    contribution χ z D S s = 0 := by
  simp only [contribution,rectangle,↓reduceIte,invisible s _ D coins T S hd h,
    sub_self,mul_zero,Finset.sum_const_zero]

def minimum (k : ℕ) := dimension k - ceiling (k+1)
def area (k : ℕ) := minimum k * (Noisy.depth k + 1)

theorem rows {k : ℕ} {t : Bits (dimension k)} (ht : t ∈ window k) :
    minimum k ≤ (ones t).card := by
  have he : ones (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Support.flip _ t) = Finset.univ \ ones t := by
    ext i
    simp [ones,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Support.flip]
  have hm := (Finset.mem_filter.mp ht).2.2
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hm
  unfold minimum
  omega

theorem necessary {k : ℕ} {t : Bits (dimension k)} (ht : t ∈ window k)
    {S : Groups (Security.count k)} (hs : Noisy.depth k < S.card)
    {u : Fin d → Position (dimension k) (Security.count k)} (hc : covers u t S) :
    area k ≤ (Finset.univ.image u).card := by
  have := Finset.card_le_card hc
  rw [Finset.card_product] at this
  exact (Nat.mul_le_mul (rows ht) hs).trans this

section Family
variable {depth : ℕ → ℕ} {Coins : ℕ → Type} [∀ k, Fintype (Coins k)]
  (random : ∀ k, ProbComp (Coins k))
  (trees : ∀ k, Vec (modulus k) (Security.count k) → Coins k →
    Tree (Position (dimension k) (Security.count k)) (ZMod (modulus k)) (depth k))

set_option maxHeartbeats 1200000 in
theorem security
    (hd : ∀ᶠ k in Filter.atTop, reads
      (liftObserver (native k) (dimension k) (publicSamples k) (L k)) (random k) (trees k))
    (ha : ∀ᶠ k in Filter.atTop, ∀ t ∈ window k, ∀ S : Groups (Security.count k), Noisy.depth k < S.card →
      avoids (trees k) t S) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (L k))) := by
  rw [circular_iff]
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [hd,ha] with k hk hh
  have he : target L k = 0 := by
    unfold target large
    apply Finset.sum_eq_zero
    intro S hs
    have hs' : Noisy.depth k < S.card := by
      simpa [Internal.Shuffle.small] using (Finset.mem_sdiff.mp hs).2
    refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Bits (dimension k))) (0:ℝ))
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    split
    next ht => exact no_rectangle t _ _ _ _ _ _ hk (hh t ht S hs')
    rfl
  rw [he,abs_zero,ENNReal.ofReal_zero]
  exact le_rfl

theorem adaptive
    (hd : ∀ᶠ k in Filter.atTop, reads
      (liftObserver (native k) (dimension k) (publicSamples k) (L k)) (random k) (trees k))
    (ha : ∀ᶠ k in Filter.atTop, ∀ A x c,
      (Finset.univ.image (Tree.path (lookup A) (trees k x c))).card < area k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (L k))) := by
  refine security L random trees hd ?_
  filter_upwards [ha] with k hk
  intro t ht S hs A x c hc
  exact (hk A x c).not_ge (necessary ht hs hc)

end Family

end FormalProof4FHE.LWE.GSWOneCircular.Sketch.Rectangle
